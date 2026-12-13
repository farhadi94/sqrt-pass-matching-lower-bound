import Matching.Board
import Matching.Instance
import Matching.Yao
import Matching.GraphStream
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# An actual matching algorithm gives a successful board

This proves a non-asymptotic inequality at any size for which the graph
fits on the two sides. We use the same list on every pass. All state
transitions, the end-of-pass event, the public matching and the loss due
to padding are explicit.
-/

namespace Matching
open Graph Schedule Comm
open scoped Classical
noncomputable section

namespace Machine
variable {U σ : Type}

/-- Block zero is always last in each round. -/
def block (m : Machine U σ) (l : ℕ → List (Edge U)) (k : ℕ) (s : σ) : σ :=
  if k = 0 then m.eof ((l k).foldl m.read s) else (l k).foldl m.read s

theorem fold_other (m : Machine U σ) (l : ℕ → List (Edge U)) (s : σ)
    (w : List ℕ) (hn : 0 ∉ w) :
    w.foldl (fun a k => m.block l k a) s =
      w.foldl (fun a k => (l k).foldl m.read a) s := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    rw [List.foldl_cons, List.foldl_cons, ih _ (by simp_all)]
    simp [block, hk]

theorem fold_round (m : Machine U σ) (l : ℕ → List (Edge U)) (p : ℕ) (s : σ) :
    (Schedule.round p).foldl (fun a k => m.block l k a) s =
      m.eof (((Schedule.round p).flatMap l).foldl m.read s) := by
  have he : Schedule.round p = (List.range' 1 p).reverse ++ [0] := by
    simpa using Schedule.round_split (p := p) (j := 1) (by omega)
  have hn : 0 ∉ (List.range' 1 p).reverse := by simp [List.mem_range']; omega
  rw [he, List.foldl_flatMap, List.foldl_append, List.foldl_append, fold_other m l s _ hn]
  simp [block]

theorem fold_runs (m : Machine U σ) (l : ℕ → List (Edge U)) (p r : ℕ) :
    (runs p r).foldl (fun a k => m.block l k a) m.start =
      m.run r ((Schedule.round p).flatMap l) := by
  induction r with
  | zero => simp [runs, run]
  | succ r ih =>
    unfold runs run at *
    rw [List.replicate_succ', List.replicate_succ', List.flatten_append,
        List.foldl_append, List.foldl_append, ih]
    simpa using fold_round m l p ((List.replicate r ((Schedule.round p).flatMap l)).foldl
      (fun s w => m.eof (w.foldl m.read s)) m.start)

end Machine

namespace Bundle
variable {Z : Type} [Fintype Z] [Nonempty Z] {p d s n : ℕ} {z ε ρ : ℝ}
    (b : Bundle Z p d z) (φ : b.Vertices ↪ Fin n)

def readBlock {σ : Type} (m : Machine (Fin n) σ) (x : b.I × b.T) :=
  m.block (b.net.segment φ x)

omit [Nonempty Z] in
theorem local_read {σ : Type} (m : Machine (Fin n) σ) :
    Board.Local b.net (b.readBlock φ m) where
  first x y h := by funext a; simp only [readBlock, Machine.block, b.net.segment_first φ x y h]
  next x y k h := by funext a; simp only [readBlock, Machine.block, b.net.segment_next φ x y k h]

def goalCount (ε : ℝ) (n : ℕ) : ℕ :=
  ⌈((Fintype.card b.B:ℝ) - ε * n) / (Fintype.card Z:ℝ)⌉₊

/-- Each success reveals one correct symbol per q units of gain. -/
theorem good_of_success {Q : Finset (Edge (Fin n))} (x : b.I × b.T)
    (h : Success ε (b.net.stream φ p x) Q) :
    Good (b.goalCount ε n) (b.net.claim x.1 (Pad.pull φ Q)) (b.net.look x.1 x.2) := by
  obtain ⟨hs, hm, hq⟩ := h
  rw [b.valid.stream_edges φ x] at hs
  have hs' := Pad.pull_subset φ hs
  refine ⟨?_, b.valid.claim_correct hs'⟩
  let num := (Finset.univ.filter fun a => (b.net.claim x.1 (Pad.pull φ Q) a).isSome).card
  have hc := b.valid.claim_card hs' (Pad.pull_matching φ hm)
  have hu := Pad.pull_card φ hs
  unfold Vertices at hu
  rw [Fintype.card_fin] at hu hq
  have ht : Q.card + Fintype.card b.B ≤ n + Fintype.card Z * num := by
    unfold num
    omega
  have htr : (Q.card:ℝ) + Fintype.card b.B ≤ n + (Fintype.card Z:ℝ) * num := by exact_mod_cast ht
  change ⌈((Fintype.card b.B:ℝ) - ε * n) / (Fintype.card Z:ℝ)⌉₊ ≤ num
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (Comm.card_pos Z), mul_comm (num:ℝ)]
  linarith

def readClaims {σ : Type} (m : Machine (Fin n) σ) (v : View p σ b.I) : b.A → Option Z :=
  b.net.claim (finish p v).2 (Pad.pull φ (m.output (finish p v).1))

omit [Nonempty Z] in
theorem claims_from_view {σ : Type} (m : Machine (Fin n) σ) (base : b.I) (x : b.I × b.T) :
    b.readClaims φ m (Board.prefixCut p (b.readBlock φ m) m.start base p x) =
      b.net.claim x.1 (Pad.pull φ (m.output (m.run p (b.net.stream φ p x)))) := by
  unfold readClaims Board.prefixCut
  rw [finish_eq]
  simp only [readBlock, Machine.fold_runs, Graph.Network.stream]

/-- Finite, explicit lower bound before sending n to infinity. -/
theorem finite_bound (hp : 0 < p)
    (hcard : Fintype.card b.I ≤ 2 ^ n) (h : Possible p n s ε ρ)
    (embed : b.Vertices ↪ Fin n) :
    (ρ - 1 / (Fintype.card Z:ℝ)) * (b.goalCount ε n:ℝ) / Fintype.card b.A ≤
      (p:ℝ) * Flow.coeff (s * cap p + n) (Fintype.card b.A) d := by
  obtain ⟨σ, fσ, hs, a, ha⟩ := h
  obtain ⟨m, hsucc⟩ := fix_coins ha (Pad.add embed (Network.pub b.P b.V b.B))
    (b.net.stream embed p) (b.valid.legal embed)
  have : Nonempty σ := ⟨m.start⟩
  let base := Classical.choice b.ni
  have hb := Board.final (b.local_read embed m) b.bound hp m.start base _
    (Board.size hs hcard)
  refine Comm.recovery _ _ (b.readClaims embed m) _ ρ _ hb (hsucc.trans ?_)
  apply Comm.avg_mono
  intro x
  simp only [b.claims_from_view]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (b.good_of_success embed x h1)).elim
  · exact zero_le_one
  · exact le_rfl

end Bundle
end
end Matching
