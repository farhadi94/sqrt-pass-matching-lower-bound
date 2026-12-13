import Matching.Comm
import Matching.Schedule

/-!
# The communication inequality of Lemma 4.1, for any alphabet

Table indices here start at zero. Player 0 has the root. Player j+1
has table j. A is the prefix type of an address at that table and L
its remaining suffix type. A product equivalence presents each independent
input coordinate together with its complement. The three replacement
laws say that replacing one coordinate leaves all others unchanged.

The deterministic board may store its entire history. A B-bit protocol
has at most 2^B possible complete public transcripts. We only require
that bound, so message lengths and board representation are immaterial.
-/

namespace Matching.Comm
open Schedule
open scoped Classical
noncomputable section

variable {p : ℕ} {Ω W σ : Type} {I A L R : ℕ → Type}

structure Lookup (p : ℕ) (Ω W : Type) (I A L R : ℕ → Type) where
  initial : Ω ≃ I 0 × R 0
  table : ∀ j, j < p → Ω ≃ (A j × I j → I (j+1)) × R (j+1)
  address : ∀ j, j < p → W ≃ A j × L j
  root_only : ∀ j hj x y, (table j hj (swapIn initial x y)).1 = (table j hj x).1
  keep_root : ∀ j hj x y, (initial (swapIn (table j hj) x y)).1 = (initial x).1
  keep_other : ∀ j hj k hk, k ≠ j → ∀ x y,
    (table k hk (swapIn (table j hj) x y)).1 = (table k hk x).1

namespace Lookup

variable (G : Lookup p Ω W I A L R)

def value : ∀ j, j ≤ p → Ω → W → I j
  | 0, _, x, _ => (G.initial x).1
  | j+1, h, x, w =>
      (G.table j h x).1 ((G.address j h w).1, value j (Nat.le_of_succ_le h) x w)

theorem earlier (j : ℕ) (hj : j < p) (r : ℕ) (hr : r ≤ j) (x y : Ω) (w : W) :
    G.value r (hr.trans hj.le) (swapIn (G.table j hj) x y) w =
      G.value r (hr.trans hj.le) x w := by
  induction r with
  | zero => exact G.keep_root j hj x y
  | succ r ih =>
    simp only [value, G.keep_other j hj r (by omega) (by omega) x y, ih (by omega)]

structure Board (G : Lookup p Ω W I A L R) (σ : Type) where
  start : σ
  playRoot : I 0 → σ → σ
  play : ∀ j, j < p → (A j × I j → I (j+1)) → σ → σ

namespace Board
variable {G} (b : G.Board σ)

def act (x : Ω) : ℕ → σ → σ
  | 0 => b.playRoot (G.initial x).1
  | j+1 => if hj : j < p then b.play j hj (G.table j hj x).1 else id

def history (j : ℕ) (x : Ω) : List σ :=
  trace (b.act x) b.start (before p (j+1))

def cut (j : ℕ) (x : Ω) : Set.range (b.history j) :=
  ⟨b.history j x, x, rfl⟩

theorem complete (x : Ω) : b.history p x = trace (b.act x) b.start (runs p p) := by
  rw [history, final_cut]

theorem root_silent (x y : Ω) : b.cut 0 (swapIn G.initial x y) = b.cut 0 x := by
  apply Subtype.ext
  apply trace_congr
  intro i hi
  cases i with
  | zero => exact (first_silent p hi).elim
  | succ j =>
    simp only [act]
    split
    next hj => rw [G.root_only j hj x y]
    next => rfl

theorem exchange (j : ℕ) (hj : j < p) (x y : Ω) (h : b.cut j x = b.cut j y) :
    b.cut j (swapIn (G.table j hj) x y) = b.cut j x ∧
    b.cut (j+1) (swapIn (G.table j hj) x y) = b.cut (j+1) x := by
  let z := swapIn (G.table j hj) x y
  have hon : b.act z (j+1) = b.act y (j+1) := by
    simp [act, hj, z, swapIn]
  have hoff : ∀ i, i ≠ j+1 → b.act z i = b.act x i := by
    intro i hi
    cases i with
    | zero => simp only [act, z, G.keep_root]
    | succ k =>
      simp only [act]
      split
      next hk => rw [show (G.table k hk z).1 = _ from G.keep_other j hj k hk (by omega) x y]
      next => rfl
  have old : trace (b.act x) b.start (before p (j+1)) =
      trace (b.act y) b.start (before p (j+1)) := congrArg Subtype.val h
  have mix := trace_mix (h := b.act z) b.start _ old (fun i => by
    by_cases e : i = j+1
    · exact .inr (e ▸ hon)
    · exact .inl (hoff i e))
  have ext := trace_extend b.start _ (gap p (j+1)) mix
    (fun i hi => hoff i (fun e => stays_silent p _ (e ▸ hi)))
  rw [← next_cut (by omega : 1 ≤ j+1) hj] at ext
  exact ⟨Subtype.ext mix, Subtype.ext ext⟩

private theorem take_trace (f : ℕ → σ → σ) (s : σ) (l r : List ℕ) :
    (trace f s (l ++ r)).take (l.length + 1) = trace f s l := by
  induction l generalizing s with
  | nil => cases r <;> rfl
  | cons i l ih => simp [trace, ih]

variable [Fintype Ω]

theorem count_step (j : ℕ) (hj : j < p) :
    Fintype.card (Set.range (b.history j)) ≤ Fintype.card (Set.range (b.history (j+1))) := by
  let f : Set.range (b.history (j+1)) → Set.range (b.history j) :=
    fun u => b.cut j u.property.choose
  apply Fintype.card_le_of_surjective f
  rintro ⟨_,x,rfl⟩
  let t := b.cut (j+1) x
  refine ⟨t, Subtype.ext ?_⟩
  suffices ∀ u v, b.history (j+1) u = b.history (j+1) v → b.history j u = b.history j v from
    this t.property.choose x t.property.choose_spec
  intro u v ht
  unfold history at ht ⊢
  rw [next_cut (by omega : 1 ≤ j+1) hj] at ht
  have hh := congrArg (List.take ((before p (j+1)).length + 1)) ht
  rw [take_trace, take_trace] at hh
  exact hh

theorem count_le (j : ℕ) (hj : j ≤ p) :
    Fintype.card (Set.range (b.history j)) ≤ Fintype.card (Set.range (b.history p)) := by
  induction hj using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j h ih => exact (b.count_step j h).trans ih

variable [Nonempty Ω] [Fintype W]
  [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
  [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
  [∀ j, Fintype (L j)] [∀ j, Nonempty (L j)]
  [∀ j, Fintype (R j)] [∀ j, Nonempty (R j)]

theorem prefix_bound (B : ℕ) (size : Fintype.card (Set.range (b.history p)) ≤ 2^B)
    (r : ℕ) (hr : r ≤ p) :
    BiasLE (b.cut r) (G.value r hr)
      (∑ j ∈ Finset.range r, Real.sqrt ((B:ℝ) /
        ((Fintype.card (A j):ℝ) * Fintype.card (I j)))) := by
  induction r with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Comm.root _ _ G.initial b.root_silent (fun _ _ => rfl)
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact Comm.step (b.cut j) (b.cut (j+1)) (G.value j (by omega)) (G.value (j+1) hr)
      (G.table j hr) (G.address j hr) B _ ((b.count_le j (by omega)).trans size)
      (fun x y h => (b.exchange j hr x y h).1) (fun x y h => (b.exchange j hr x y h).2)
      (G.earlier j hr j le_rfl) (fun _ _ => rfl) (ih (by omega))

/-- The unequal-size sum in the communication claim. The decoder may choose
its addresses after reading the entire transcript. -/
theorem communication_bound [Nonempty W] (B k : ℕ) (ρ : ℝ)
    (size : Fintype.card (Set.range (b.history p)) ≤ 2^B)
    (claim : List σ → W → Option (I p))
    (success : ρ ≤ prob fun x => Good k (claim (b.history p x)) (G.value p le_rfl x)) :
    (ρ - 1 / (Fintype.card (I p):ℝ)) * k / Fintype.card W ≤
      ∑ j ∈ Finset.range p, Real.sqrt ((B:ℝ) /
        ((Fintype.card (A j):ℝ) * Fintype.card (I j))) := by
  have h := b.prefix_bound B size p le_rfl
  exact Comm.recovery (b.cut p) (G.value p le_rfl)
    (fun t : Set.range (b.history p) => claim t.val) k ρ _ h success

end Board

/-! ## Realizing the lookup game on the literal product of all tables -/

namespace Product
variable (p : ℕ) (Y : Fin p → Type) (I : ℕ → Type)

abbrev Address := (i : Fin p) → Y i
abbrev Prefix (j : ℕ) := (i : {i : Fin p // i.val ≤ j}) → Y i.val
abbrev Suffix (j : ℕ) := (i : {i : Fin p // ¬ i.val ≤ j}) → Y i.val
abbrev Table (j : ℕ) := Prefix p Y j × I j → I (j+1)
abbrev Tables := (i : Fin p) → Table p Y I i.val
abbrev Input := I 0 × Tables p Y I

def Rest : ℕ → Type
  | 0 => Tables p Y I
  | j+1 => ((k : {i : Fin p // i.val ≠ j}) → Table p Y I k.val.val) × I 0

def split (j : ℕ) (hj : j < p) : Input p Y I ≃ Table p Y I j × Rest p Y I (j+1) where
  toFun x := (x.2 ⟨j,hj⟩, (fun k => x.2 k.val), x.1)
  invFun y := (y.2.2, fun k => if h : k.val = j then h.symm ▸ y.1 else y.2.1 ⟨k,h⟩)
  left_inv x := by
    refine Prod.ext rfl ?_
    funext k
    by_cases hk : k.val = j
    · obtain rfl : k = ⟨j,hj⟩ := Fin.ext hk
      simp
    · simp [hk]
  right_inv y := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp
    · funext k
      simp [k.property]

/-- Independent uniform entries, with shared addresses indexed only by
child labels. Player j+1 sees the prefix through child j, inclusive. -/
def game : Lookup p (Input p Y I) (Address p Y) I (Prefix p Y) (Suffix p Y) (Rest p Y I) where
  initial := Equiv.refl _
  table := split p Y I
  address j _ := Equiv.piEquivPiSubtypeProd (fun k => k.val ≤ j) Y
  root_only _ _ _ _ := rfl
  keep_root _ _ _ _ := rfl
  keep_other j hj k hk h x y := by
    simp [swapIn, split, h]

variable [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]

instance (j : ℕ) : Fintype (Rest p Y I j) := by
  cases j <;> unfold Rest <;> infer_instance

instance (j : ℕ) : Nonempty (Rest p Y I j) := by
  cases j <;> unfold Rest <;> infer_instance

/-- The exact communication inequality on the product game. -/
theorem lookup_bound (b : (game p Y I).Board σ) (B k : ℕ) (ρ : ℝ)
    (size : Fintype.card (Set.range (b.history p)) ≤ 2^B)
    (claim : List σ → Address p Y → Option (I p))
    (success : ρ ≤ prob fun x =>
      Good k (claim (b.history p x)) ((game p Y I).value p le_rfl x)) :
    (ρ - 1 / (Fintype.card (I p):ℝ)) * k / Fintype.card (Address p Y) ≤
      ∑ j ∈ Finset.range p, Real.sqrt ((B:ℝ) /
        ((Fintype.card (Prefix p Y j):ℝ) * Fintype.card (I j))) :=
  b.communication_bound B k ρ size claim success

end Product
end Lookup
end
end Matching.Comm
