import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential growth versus polylogarithmic factors
-/

namespace Matching

open Filter

noncomputable def rate (p n : ℕ) : ℝ := Real.log n / (Real.log (Real.log n)) ^ p

theorem tendsto_loglog :
    Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- One term of the exponential series suffices to dominate any fixed
multiple of log log n. -/
theorem rate_gt_linear (p : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * Real.log (Real.log n) < rate p n := by
  let f : ℝ := (p + 2).factorial
  have hf : 0 < f := by unfold f; exact_mod_cast Nat.factorial_pos _
  filter_upwards [eventually_gt_atTop 1, tendsto_loglog.eventually_gt_atTop 0,
    tendsto_loglog.eventually_gt_atTop (A * f)] with n hn hx ht
  let x := Real.log (Real.log n)
  have hx' : 0 < x := hx
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have he : x ^ (p + 2) / f ≤ Real.log n := by
    simpa only [x, Real.exp_log hlog] using Real.pow_div_factorial_le_exp x hx'.le (p + 2)
  apply (lt_div_iff₀ (pow_pos hx' p)).mpr
  apply lt_of_lt_of_le _ he
  apply (lt_div_iff₀ hf).mpr
  calc
    A * x * x ^ p * f = A * f * (x * x ^ p) := by ring
    _ < x * (x * x ^ p) := mul_lt_mul_of_pos_right ht (by positivity)
    _ = x ^ (p + 2) := by ring

theorem tendsto_rate (p : ℕ) : Tendsto (rate p) atTop atTop := by
  apply tendsto_atTop.2
  intro A
  filter_upwards [rate_gt_linear p |A|, tendsto_loglog.eventually_ge_atTop 1] with n hn hx
  exact (le_abs_self A).trans ((le_mul_of_one_le_right (abs_nonneg A) hx).trans hn.le)

/-- Exponentiating a positive multiple of the rate beats every
polylogarithmic factor, with arbitrary fixed leading constant. -/
theorem rate_dominates (p : ℕ) {c : ℝ} (hc : 0 < c) (a : ℕ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (Real.log n) ^ a < Real.exp (c * rate p n) := by
  filter_upwards [eventually_gt_atTop 1, tendsto_loglog.eventually_ge_atTop 1,
    rate_gt_linear p ((|K| + a) / c)] with n hn hx hr
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hK : K ≤ |K| * Real.log (Real.log n) :=
    (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg K) hx)
  have hbound : K + (a : ℝ) * Real.log (Real.log n) < c * rate p n := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc, add_mul, mul_comm (rate p n)] at hr
    exact lt_of_le_of_lt (add_le_add_left hK _) hr
  calc
    _ < Real.exp K * (Real.log n) ^ a :=
      mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp K]) (pow_pos hlog _)
    _ = Real.exp (K + (a : ℝ) * Real.log (Real.log n)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hlog]
    _ < _ := Real.exp_lt_exp.mpr hbound

end Matching
