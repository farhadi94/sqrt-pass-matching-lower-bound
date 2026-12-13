import Matching.Passes
import Matching.Fractional
import Matching.Main
import Matching.General
import Matching.Lookup
import Matching.GeometricSum
import Matching.FullGraph

/-!
# Semi-streaming maximum matching in adversarial order

The statements of the paper are in Matching.Main. The two theorems below
are sharper. They apply to general simple graphs, with the number
of vertices denoted by N. A matching must be output as a set of input
edges. The optimum value is provided for free. The order of the edge
list is arbitrary and repeated on all passes.

The stronger promise version, with the additional help of a public
maximal matching on bipartite graphs, is in Matching.Passes. The same
bounds for fractional matchings are in Matching.Fractional.
-/

namespace Matching
open Filter

/-- Quantitative lower bound for any fixed positive pass budget. The
function rate p N is log N divided by (log log N)^p. -/
theorem matching_space_lower_bound {p : ℕ} {ε ρ : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hρ : 0 < ρ)
    (hgap : ε < 1 / (4 * (p:ℝ)^2 - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ s : ℕ,
      GeneralPossible p N s ε ρ →
      (N:ℝ) * Real.exp (c * (Real.log N / (Real.log (Real.log N)) ^ p)) ≤ s := by
  obtain ⟨c, hc, bound⟩ := space_lower_bound hp hε hρ hgap
  refine ⟨c, hc, ?_⟩
  filter_upwards [bound] with N hN
  exact fun s h => hN s (general_to_tape h)

/-- For each fixed accuracy, success probability and semi-streaming
budget, every algorithm at every sufficiently large size needs at least
the displayed number of passes. Both p and s can depend on N. -/
theorem matching_pass_lower_bound {ε ρ : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1/3) (hρ : 0 < ρ) (K : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p s : ℕ,
      (s:ℝ) ≤ K * N * (Real.log N)^a →
      GeneralPossible p N s ε ρ →
      ⌈Real.sqrt (1/ε + 1) / 2⌉₊ ≤ p := by
  filter_upwards [pass_lower_bound hε hsmall hρ K a] with N hN
  exact fun p s hs h => hN p s hs (general_to_tape h)

/-- A numerical consequence of the exact ceiling. -/
theorem six_passes_for_99_percent {ρ : ℝ} (hρ : 0 < ρ) (K : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p s : ℕ,
      (s:ℝ) ≤ K * N * (Real.log N)^a →
      GeneralPossible p N s (1/100) ρ → 6 ≤ p := by
  have h : 5 < ⌈Real.sqrt (1 / (1/100) + 1) / 2⌉₊ := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  filter_upwards [matching_pass_lower_bound (ε := 1/100)
      (by norm_num) (by norm_num) hρ K a] with N hN
  exact fun p s hs hA => Nat.le_trans h (hN p s hs hA)

end Matching
