import Matching.Model
import Matching.OnlineOverhead
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Time-dependent transitions and write-only output

The online algorithm gets the pass number and the position within a pass
for free. On every event it can write a list of edges. Success concerns the
union of all reports, so repeated reports of the same edge are harmless.
Every coin value determines a complete program, including transitions at
all times. The simulation uses two bounded counters and a partial map from
left vertices to right vertices. A collision that rules out success sets a
permanent failure flag.
-/

namespace Matching
open Graph
open scoped Classical
noncomputable section

/-- The first two arguments of step are the zero-based pass and position.
A value of none marks the end of a pass. The step only sees the current
state and event, so the output tape is write-only. -/
structure OnlineMachine (U σ : Type) where
  start : σ
  step : ℕ → ℕ → σ → Option (Edge U) → σ × List (Edge U)
  output : σ → List (Edge U)

namespace OnlineMachine
variable {U σ : Type}

/-- This history defines the mathematical semantics of one run. Only
memory is charged to the online algorithm. -/
structure History (U σ : Type) where
  memory : σ
  pass : ℕ
  pos : ℕ
  written : List (Edge U)

def startHistory (m : OnlineMachine U σ) : History U σ := ⟨m.start, 0, 0, []⟩

def advance (m : OnlineMachine U σ) (s : History U σ) (e : Option (Edge U)) : History U σ :=
  let out := m.step s.pass s.pos s.memory e
  ⟨out.1, if e.isSome then s.pass else s.pass + 1,
    if e.isSome then s.pos + 1 else 0, s.written ++ out.2⟩

def read (m : OnlineMachine U σ) (s : History U σ) (e : Edge U) : History U σ :=
  m.advance s (some e)

def scan (m : OnlineMachine U σ) (s : History U σ) (xs : List (Edge U)) : History U σ :=
  m.advance (xs.foldl m.read s) none

def run (m : OnlineMachine U σ) (p : ℕ) (xs : List (Edge U)) : History U σ :=
  (List.replicate p xs).foldl m.scan m.startHistory

def result (m : OnlineMachine U σ) (p : ℕ) (xs : List (Edge U)) : Finset (Edge U) :=
  let s := m.run p xs
  (s.written ++ m.output s.memory).toFinset

end OnlineMachine

/-- A finite tape with arbitrary nonnegative real weights. It can affect
the entire program, and so can the public maximal matching. -/
structure OnlineAlgorithm (U σ : Type) where
  Coin : Type
  [finite : Fintype Coin]
  mass : Coin → ℝ
  nonneg : ∀ r, 0 ≤ mass r
  total : ∑ r, mass r = 1
  scan : Finset (Edge U) → Coin → OnlineMachine U σ

attribute [instance] OnlineAlgorithm.finite

def OnlineAlgorithm.Works {U σ : Type} [Fintype U] (a : OnlineAlgorithm U σ)
    (p : ℕ) (ε ρ : ℝ) : Prop :=
  ∀ pub xs, Legal pub xs →
    ρ ≤ ∑ r, a.mass r * (if Success ε xs ((a.scan pub r).result p xs) then (1 : ℝ) else 0)

def OnlinePossible (p n bits : ℕ) (ε ρ : ℝ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ), Fintype.card σ ≤ 2 ^ bits ∧
    ∃ a : OnlineAlgorithm (Fin n) σ, a.Works p ε ρ

namespace OnlineMachine
variable {U σ : Type}

private abbrev Buffer (U : Type) := Option (U → Option U)

private def neighbors (Q : Finset (Edge U)) (x : U) : Option U :=
  if h : ∃ y, (x,y) ∈ Q then some h.choose else none

private def store (Q : Finset (Edge U)) : Buffer U :=
  if IsMatching Q then some (neighbors Q) else none

variable [Fintype U]

private def edges (f : U → Option U) : Finset (Edge U) :=
  Finset.univ.filter (fun e => f e.1 = some e.2)

private def restore : Buffer U → Finset (Edge U)
  | none => ∅
  | some f => edges f

private def emit (b : Buffer U) (xs : List (Edge U)) : Buffer U :=
  match b with
  | none => none
  | some f => store (edges f ∪ xs.toFinset)

private theorem edges_neighbors {Q : Finset (Edge U)} (hQ : IsMatching Q) :
    edges (neighbors Q) = Q := by
  ext ⟨x,y⟩
  rw [edges, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change neighbors Q x = some y ↔ (x,y) ∈ Q
  unfold neighbors
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · intro he
      rw [← he]
      exact h.choose_spec
    · intro he
      exact congrArg Prod.snd (hQ.1 h.choose_spec he rfl)
  next h =>
    exact iff_of_false (by simp) (fun he => h ⟨y, he⟩)

private theorem restore_store {Q : Finset (Edge U)} (hQ : IsMatching Q) :
    restore (store Q) = Q := by
  rw [store, ite_eq_left hQ, restore, edges_neighbors hQ]

/-- A violation of the matching constraint cannot be repaired by further
writes. Therefore the buffer update is exact even on failed runs. -/
private theorem emit_store (xs ys : List (Edge U)) :
    emit (store xs.toFinset) ys = store (xs ++ ys).toFinset := by
  rw [List.toFinset_append]
  by_cases h : IsMatching xs.toFinset
  · rw [store, ite_eq_left h, emit, edges_neighbors h]
  · have hu : ¬ IsMatching (xs.toFinset ∪ ys.toFinset) := by
      intro h'
      have hsub : xs.toFinset ⊆ xs.toFinset ∪ ys.toFinset := Finset.subset_union_left
      exact h ⟨h'.1.mono (Finset.coe_subset.mpr hsub), h'.2.mono (Finset.coe_subset.mpr hsub)⟩
    rw [store, ite_eq_right h, emit, store, ite_eq_right hu]

abbrev State (U σ : Type) [Fintype U] (p : ℕ) :=
  σ × (Fin (p+1) × Fin (Fintype.card U ^ 2 + 1)) × Option (U → Option U)

private def compress (p : ℕ) (s : History U σ) : State U σ p :=
  (s.memory, (Fin.ofNat _ s.pass, Fin.ofNat _ s.pos), store s.written.toFinset)

private def tick (m : OnlineMachine U σ) {p : ℕ} (s : State U σ p)
    (e : Option (Edge U)) : State U σ p :=
  let pass := s.2.1.1.val
  let pos := s.2.1.2.val
  let out := m.step pass pos s.1 e
  (out.1, (Fin.ofNat _ (if e.isSome then pass else pass + 1),
    Fin.ofNat _ (if e.isSome then pos + 1 else 0)), emit s.2.2 out.2)

def compile (m : OnlineMachine U σ) (p : ℕ) : Machine U (State U σ p) where
  start := compress p m.startHistory
  read s e := m.tick s (some e)
  eof s := m.tick s none
  output s := restore (emit s.2.2 (m.output s.1))

private theorem tick_compress (m : OnlineMachine U σ) {p : ℕ} (s : History U σ)
    (e : Option (Edge U)) (hp : s.pass ≤ p) (hi : s.pos ≤ Fintype.card U ^ 2) :
    m.tick (compress p s) e = compress p (m.advance s e) := by
  simp only [tick, compress, advance, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr hp),
    Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr hi), emit_store]

private theorem reads (m : OnlineMachine U σ) {p : ℕ} (s : History U σ)
    (xs : List (Edge U)) (hp : s.pass ≤ p) (hi : s.pos + xs.length ≤ Fintype.card U ^ 2) :
    xs.foldl (m.compile p).read (compress p s) = compress p (xs.foldl m.read s) ∧
    (xs.foldl m.read s).pass = s.pass ∧ (xs.foldl m.read s).pos = s.pos + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons e xs ih =>
    rw [List.length_cons] at hi
    simp only [List.foldl_cons, List.length_cons]
    have hread : (m.compile p).read (compress p s) e = compress p (m.read s e) :=
      tick_compress m s (some e) hp (by omega)
    rw [hread]
    have hpos : (m.read s e).pos = s.pos + 1 := rfl
    obtain ⟨he, ht, hl⟩ := ih (m.read s e) hp (by rw [hpos]; omega)
    refine ⟨he, ht, ?_⟩
    rw [hl, hpos]
    omega

private theorem passes (m : OnlineMachine U σ) {p : ℕ} (s : History U σ)
    (t : ℕ) (xs : List (Edge U)) (hp : s.pass + t ≤ p)
    (hi : s.pos = 0) (hlen : xs.length ≤ Fintype.card U ^ 2) :
    (List.replicate t xs).foldl
        (fun st l => (m.compile p).eof (l.foldl (m.compile p).read st)) (compress p s) =
      compress p ((List.replicate t xs).foldl m.scan s) := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    obtain ⟨he, ht, hl⟩ := reads m s xs (show s.pass ≤ p by omega) (by omega)
    have hend : (m.compile p).eof (compress p (xs.foldl m.read s)) =
        compress p (m.scan s xs) :=
      tick_compress m _ none (by omega) (by omega)
    rw [he, hend]
    apply ih
    · change (xs.foldl m.read s).pass + 1 + t ≤ p
      omega
    · rfl

/-- On a successful output the compiled program reports exactly the
original set of edges. The bound on the clock uses stream distinctness. -/
theorem compile_output (m : OnlineMachine U σ) (p : ℕ) (xs : List (Edge U))
    (hxs : xs.Nodup) (hQ : IsMatching (m.result p xs)) :
    (m.compile p).output ((m.compile p).run p xs) = m.result p xs := by
  have hn : xs.length ≤ Fintype.card U ^ 2 := by
    rw [← List.toFinset_card_of_nodup hxs]
    exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_prod, pow_two])
  have hr : (m.compile p).run p xs = compress p (m.run p xs) :=
    passes m m.startHistory p xs (by simp [startHistory]) rfl hn
  rw [hr]
  simp only [compile, compress, emit_store]
  exact restore_store hQ

end OnlineMachine

namespace OnlineAlgorithm
variable {U σ : Type} [Fintype U]

def compile (a : OnlineAlgorithm U σ) (p : ℕ) : Algorithm U (OnlineMachine.State U σ p) where
  Coin := a.Coin
  mass := a.mass
  nonneg := a.nonneg
  total := a.total
  scan pub r := (a.scan pub r).compile p

theorem compile_works {a : OnlineAlgorithm U σ} {p : ℕ} {ε ρ : ℝ}
    (h : a.Works p ε ρ) : (a.compile p).Works p ε ρ := by
  intro pub xs hx
  apply le_trans (h pub xs hx)
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (a.nonneg r)
  by_cases hgood : Success ε xs ((a.scan pub r).result p xs)
  · simp only [compile, OnlineMachine.compile_output _ _ _ hx.distinct hgood.2.1, le_refl]
  · rw [ite_eq_right hgood]
    split <;> norm_num

end OnlineAlgorithm

/-- Online reporting, free clocks and random tapes fit the ordinary
streaming model after adding the explicitly bounded storage overhead. -/
theorem online_to_possible {p n bits : ℕ} {ε ρ : ℝ} (h : OnlinePossible p n bits ε ρ) :
    Possible p n (bits + onlineOverhead p n) ε ρ := by
  obtain ⟨σ, hσ, hbits, a, ha⟩ := h
  refine ⟨OnlineMachine.State (Fin n) σ p, inferInstance, ?_, a.compile p,
    OnlineAlgorithm.compile_works ha⟩
  simp only [OnlineMachine.State, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
    Fintype.card_fin, pow_add]
  rw [Nat.add_comm ((n+1)^n) 1]
  exact Nat.mul_le_mul hbits (onlineOverhead_card p n)

end
end Matching
