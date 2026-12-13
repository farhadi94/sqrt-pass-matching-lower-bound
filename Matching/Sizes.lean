import Matching.PortsGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex costs and the accuracy threshold

Counts are divided by the number of complete addresses. These two
recursions avoid any asymptotic estimates in the calculation of 4p²−1.
Only the real parameter z is sent to one, with the depth held fixed.
-/

namespace Matching.Sizes
open Filter Topology
noncomputable section

/-- At depth zero each encoded symbol has q positions. -/
def live (q z : ℝ) : ℕ → ℝ
  | 0 => q
  | s+1 => z * (portBands (s+1) : ℝ) * live q z s / (2 * ((s:ℝ)+1))

/-- Cost of the two port arrays at the current level plus all children. -/
def nodes (q z : ℝ) : ℕ → ℝ
  | 0 => 0
  | s+1 => 2 * (portBands (s+1) : ℝ) * live q z s + nodes q z s

def cost (q z : ℝ) (p : ℕ) := nodes q z p - live q z p

def density (g : ℕ) : ℝ := 1 - 2 / (g : ℝ)

theorem level_one (q : ℝ) (s : ℕ) : (portBands (s+1) : ℝ) * live q 1 s = q := by
  induction s with
  | zero => simp [portBands, live]
  | succ s ih =>
    have h : (portBands (s+1+1) : ℝ) = 2 * ((s:ℝ)+1) := by
      simp [portBands]
    rw [h, live, one_mul, ih, mul_div_cancel₀ _ (by positivity)]

theorem live_one (q : ℝ) {p : ℕ} (hp : 0 < p) : 2 * (p:ℝ) * live q 1 p = q := by
  cases p with
  | zero => omega
  | succ p =>
    rw [live, one_mul, level_one, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]

theorem nodes_one (q : ℝ) (s : ℕ) : nodes q 1 s = 2 * (s:ℝ) * q := by
  induction s with
  | zero => simp [nodes]
  | succ s ih =>
    rw [nodes, mul_assoc, level_one, ih, Nat.cast_succ]
    ring

theorem ratio_one (q : ℝ) {p : ℕ} (hp : 0 < p) :
    cost q 1 p = (4 * (p:ℝ)^2 - 1) * live q 1 p := by
  rw [cost, nodes_one]
  calc
    _ = 2 * (p:ℝ) * (2 * (p:ℝ) * live q 1 p) - live q 1 p := by rw [live_one q hp]
    _ = _ := by ring

theorem continuous_live (q : ℝ) (s : ℕ) : Continuous fun z => live q z s := by
  induction s with
  | zero => exact continuous_const
  | succ s ih =>
    simp only [live]
    exact ((continuous_id.mul continuous_const).mul ih).div_const _

theorem continuous_nodes (q : ℝ) (s : ℕ) : Continuous fun z => nodes q z s := by
  induction s with
  | zero => exact continuous_const
  | succ s ih =>
    simp only [nodes]
    exact (continuous_const.mul (continuous_live q s)).add ih

theorem density_tendsto : Tendsto density atTop (𝓝 1) := by
  have hx : Tendsto (fun n : ℕ => 2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => 1 - 2 / (n:ℝ)) atTop (𝓝 1)
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub hx

/-- A positive guard can be chosen once, before choosing the graph size. -/
theorem choose_guard {p : ℕ} (hp : 0 < p) {ε q : ℝ} (hq : 0 < q)
    (hε : ε * (4 * (p:ℝ)^2 - 1) < 1) :
    ∃ g : ℕ, 2 < g ∧ 0 < cost q (density g) p ∧ 0 < live q (density g) p ∧
      ε * cost q (density g) p < live q (density g) p := by
  have hpos : 0 < live q 1 p := by
    have h := live_one q hp
    by_contra! h'
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h')) (h.symm ▸ hq)
  have hcost : 0 < cost q 1 p := by
    rw [ratio_one q hp]
    have hp' : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
    exact mul_pos (by nlinarith) hpos
  have hgap : ε * cost q 1 p < live q 1 p := by
    rw [ratio_one q hp, ← mul_assoc]
    exact (mul_lt_mul_of_pos_right hε hpos).trans_eq (one_mul _)
  have h1 : Tendsto (fun g => live q (density g) p) atTop (𝓝 (live q 1 p)) :=
    ((continuous_live q p).tendsto 1).comp density_tendsto
  have h2 : Tendsto (fun g => cost q (density g) p) atTop (𝓝 (cost q 1 p)) :=
    (((continuous_nodes q p).sub (continuous_live q p)).tendsto 1).comp density_tendsto
  have h3 : ∀ᶠ g : ℕ in atTop, ε * cost q (density g) p < live q (density g) p := by
    filter_upwards [(h1.sub (h2.const_mul ε)).eventually_const_lt
      (sub_pos.mpr hgap)] with g h
    exact sub_pos.mp h
  exact ((eventually_gt_atTop 2).and ((h2.eventually_const_lt hcost).and
    ((h1.eventually_const_lt hpos).and
      h3))).exists

/-- Convert the integer active count of the modular construction to one
multiplicative step in the live count. -/
theorem live_step {g m a s : ℕ} (hg : 2 < g) (q : ℝ)
    (ha : (2 * (s+1) * g) * a = ((g-2)*portBands (s+1))*m) :
    (a:ℝ) * live q (density g) s = (m:ℝ) * live q (density g) (s+1) := by
  have hg' : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have h : 2 * ((s:ℝ)+1) * (g:ℝ) * (a:ℝ) =
      ((g:ℝ)-2) * (portBands (s+1) : ℝ) * (m:ℝ) := by
    have hl := congrArg (Nat.cast : ℕ → ℝ) ha
    push_cast [Nat.cast_sub hg.le] at hl
    exact hl
  let r := live q (density g) s
  change (a:ℝ) * r = (m:ℝ) * (density g * (portBands (s+1):ℝ) * r / (2*((s:ℝ)+1)))
  have hd : density g = ((g:ℝ)-2)/g := by
    rw [density, sub_div, div_self hg'.ne']
  rw [hd]
  field_simp
  linear_combination r * h

end
end Matching.Sizes
