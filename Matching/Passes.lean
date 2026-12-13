import Matching.LowerBound
import Matching.Transfer
import Matching.Tape

/-!
# Pass lower bound for randomized semi-streaming matching

N is the total number of vertices. Two sides of size floor(N/2) are
used for the edges. When N is odd, the remaining vertex is isolated.
The space lower bound quantifies over all algorithms at every sufficiently
large size. The pass corollary is uniform in the proposed pass count.
-/

namespace Matching
open Filter
open scoped Classical
noncomputable section

/-- The sharp number of passes. The paper states it as Ω(1/√ε). -/
def required (ε : ℝ) : ℕ := ⌈Real.sqrt (1/ε + 1) / 2⌉₊

/-- A zero-pass program can produce the same output after one idle pass. -/
def idle {U σ : Type} (m : OnlineMachine U σ) : OnlineMachine U σ where
  start := m.start
  step _ _ s _ := (s, [])
  output := m.output

theorem idle_result {U σ : Type} (m : OnlineMachine U σ) (xs : List (Edge U)) :
    (idle m).result 1 xs = m.result 0 xs := by
  have h (s : OnlineMachine.History U σ) :
      (xs.foldl (idle m).read s).memory = s.memory ∧
      (xs.foldl (idle m).read s).written = s.written := by
    induction xs generalizing s with
    | nil => exact ⟨rfl, rfl⟩
    | cons e xs ih =>
      rw [List.foldl_cons]
      simpa [OnlineMachine.read, OnlineMachine.advance, idle] using ih ((idle m).read s e)
  obtain ⟨hm, hw⟩ := h (idle m).startHistory
  simp only [OnlineMachine.result, OnlineMachine.run, OnlineMachine.scan,
             List.replicate_succ, List.replicate_zero, List.foldl_cons, List.foldl_nil,
             OnlineMachine.advance, hm, hw]
  simp [idle, OnlineMachine.startHistory]

theorem zero_to_one {n s : ℕ} {ε ρ : ℝ} (h : TapePossible 0 n s ε ρ) :
    TapePossible 1 n s ε ρ := by
  obtain ⟨σ, fσ, hs, a, ha⟩ := h
  let a' : TapeAlgorithm (Fin n) σ := {a with scan := fun pub r => idle (a.scan pub r)}
  refine ⟨σ, fσ, hs, a', ?_⟩
  intro pub xs hl
  simpa only [a', idle_result] using ha pub xs hl

/-- The quantitative theorem, on simple bipartite inputs with a public
maximal matching, including online output, a free clock, and arbitrary
random tapes. The exponent uses natural logarithms. -/
theorem space_lower_bound {p : ℕ} {ε ρ : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (hρ : 0 < ρ) (hgap : ε < 1 / (4 * (p:ℝ)^2 - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, TapePossible p (N/2) s ε ρ →
        (N:ℝ) * Real.exp (c * rate p N) ≤ s := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hmul := (lt_div_iff₀ (by nlinarith : 0 < 4 * (p:ℝ)^2 - 1)).mp hgap
  obtain ⟨c, hc, main⟩ := transfer (machine_space_bound hp hε hρ hmul)
  refine ⟨c/4, by positivity, ?_⟩
  filter_upwards [half_bound p hc, tendsto_half.eventually main] with N hn hl
  intro s a
  exact hn.trans (hl s (tape_to_online a))

theorem gap_of_lt {p : ℕ} {ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (h : p < required ε) : ε < 1 / (4 * (p:ℝ)^2 - 1) := by
  have h1 : (p:ℝ) < Real.sqrt (1/ε + 1) / 2 :=
    lt_of_not_ge (fun h' => h.not_ge (Nat.ceil_le.mpr h'))
  have h2 := (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp h1
  have h3 := pow_lt_pow_left₀ h2 (by positivity) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at h3
  have h4 : 4 * (p:ℝ)^2 - 1 < 1/ε := by linarith
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  rw [lt_div_iff₀ (by nlinarith : 0 < 4 * (p:ℝ)^2 - 1), mul_comm]
  exact (lt_div_iff₀ hε).mp h4

/-- The space obstruction for a fixed positive pass count. -/
theorem exclude {p : ℕ} {ε ρ : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hρ : 0 < ρ) (hgap : ε < 1 / (4 * (p:ℝ)^2 - 1)) (K : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ K * N * (Real.log N)^a →
      ¬ TapePossible p (N/2) s ε ρ := by
  obtain ⟨c, hc, hl⟩ := space_lower_bound hp hε hρ hgap
  filter_upwards [hl, rate_dominates p hc a K, eventually_gt_atTop 0] with N hn hpoly hN
  intro s hs possible
  have hlt := mul_lt_mul_of_pos_left hpoly (Nat.cast_pos.mpr hN)
  have hcontra := (hn s possible).trans hs
  linarith only [hlt, hcontra]

/-- An exact integer lower bound. The constants of the space bound and
the success probability are fixed before the vertex count is chosen. -/
theorem pass_lower_bound {ε ρ : ℝ} (hε : 0 < ε) (hsmall : ε < 1/3) (hρ : 0 < ρ)
    (K : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p s : ℕ, (s:ℝ) ≤ K * N * (Real.log N)^a →
      TapePossible p (N/2) s ε ρ → ⌈Real.sqrt (1/ε+1) / 2⌉₊ ≤ p := by
  have all : ∀ p ∈ Finset.range (required ε), ∀ᶠ N : ℕ in atTop,
      ∀ s : ℕ, (s:ℝ) ≤ K * N * (Real.log N)^a → ¬TapePossible p (N/2) s ε ρ := by
    intro p hp
    cases p with
    | zero =>
      have h1 : ε < 1 / (4 * ((1:ℕ):ℝ)^2 - 1) := by norm_num; exact hsmall
      filter_upwards [exclude (by decide : 0 < 1) hε hρ h1 K a] with N hx
      exact fun s hs h => hx s hs (zero_to_one h)
    | succ p =>
      have hpos := Nat.succ_pos p
      exact exclude hpos hε hρ (gap_of_lt hpos hε (Finset.mem_range.mp hp)) K a
  filter_upwards [(Filter.eventually_all_finset (Finset.range (required ε))).mpr all] with N hN
  intro p s hs h
  exact le_of_not_gt fun hp => hN p (Finset.mem_range.mpr hp) s hs h

end
end Matching
