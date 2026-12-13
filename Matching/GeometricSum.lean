import Matching.Sizes

/-!
# The exact size of the graph

The main proof in Sizes uses continuity of two polynomials at one.
Here we independently derive the finite geometric sum for the size of the graph
for every positive band density, before taking the limit.
-/

namespace Matching.Sizes
open Filter Topology
noncomputable section

theorem live_scale (q z : ℝ) (s : ℕ) : live q z s = z^s * live q 1 s := by
  induction s with
  | zero => simp [live]
  | succ s ih =>
    simp only [live, ih, pow_succ]
    ring

theorem live_formula (q z : ℝ) {p : ℕ} (hp : 0 < p) :
    live q z p = q * z^p / (2*(p:ℝ)) := by
  rw [live_scale, eq_div_iff (by positivity : 2 * (p:ℝ) ≠ 0)]
  calc
    _ = z^p * (2 * (p:ℝ) * live q 1 p) := by ring
    _ = _ := by rw [live_one q hp, mul_comm]

theorem nodes_formula (q z : ℝ) (p : ℕ) :
    nodes q z p = 2*q * ∑ j ∈ Finset.range p, z^j := by
  induction p with
  | zero => simp [nodes]
  | succ p ih =>
    rw [nodes, ih, live_scale, Finset.sum_range_succ]
    linear_combination 2 * z^p * level_one q p

private theorem reflect {z : ℝ} (hz : 0 < z) (p : ℕ) :
    z^p * (∑ j ∈ Finset.range p, 1 / z^(j+1)) =
      ∑ j ∈ Finset.range p, z^j := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j => z^j) p]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [← mul_div_assoc, mul_one, div_eq_iff (by positivity : z^(j+1) ≠ 0), ← pow_add]
  congr 1
  omega

theorem ratio_formula {q z : ℝ} {p : ℕ} (hq : 0 < q) (hz : 0 < z) (hp : 0 < p) :
    cost q z p / live q z p =
      4 * (p:ℝ) * (∑ j ∈ Finset.range p, 1 / z^(j+1)) - 1 := by
  rw [cost, nodes_formula, live_formula q z hp, ← reflect hz p]
  field_simp
  ring

theorem ratio_limit {q : ℝ} {p : ℕ} (hq : 0 < q) (hp : 0 < p) :
    Tendsto (fun z : ℝ => cost q z p / live q z p) (𝓝 1) (𝓝 (4 * (p:ℝ)^2 - 1)) := by
  have h₁ : live q 1 p ≠ 0 := by rw [live_formula q 1 hp]; positivity
  have h₂ : cost q 1 p / live q 1 p = 4 * (p:ℝ)^2 - 1 := by
    rw [ratio_one q hp, mul_div_cancel_right₀ _ h₁]
  rw [← h₂]
  exact (((continuous_nodes q p).sub (continuous_live q p)).tendsto 1).div
    ((continuous_live q p).tendsto 1) h₁

end
end Matching.Sizes
