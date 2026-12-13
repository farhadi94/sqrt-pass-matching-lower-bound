import Matching.DimensionsRate

/-!
# Choosing the number of rows at each depth

All logarithms are natural. We make the row exponents a geometric
progression with integer ratio h of order log log n. The cumulative
upper bound on the number of addresses telescopes. This leaves a factor
exp(c log n / (log log n)^p) available at every level.
-/

namespace Matching

open Filter

/-- Purely integer accounting. With k(s) = m h^(s−1) one can pay for
a factor 2^m at every level, including the bottom where u(0) = 1. -/
private theorem integer_schedule {C m r h p n : ℕ} (hp : 0 < p) (hm : 0 < m) (hC : C ≤ h)
    (hh : h = 1 + C * r) (hcap : m * h ^ p ≤ 2 ^ r) (hn : 2 ^ (m * h ^ p * 2) ≤ n) :
    ∃ k u : ℕ → ℕ, u 0 = 1 ∧ u p ^ 2 ≤ n ∧ 2 ^ k p ≤ n ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ p → 0 < k s ∧
        u (s-1) * (C * k s) ^ (C * k s) ≤ u s ∧ u (s-1) * 2 ^ m ≤ 2 ^ k s := by
  let k (s : ℕ) := m * h ^ (s-1)
  let u (s : ℕ) := 2 ^ (m * h ^ s - m)
  have hh' : 0 < h := by omega
  refine ⟨k, u, by simp [u], ?_, ?_, ?_⟩
  · unfold u
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hn
  · have he : k p ≤ m * h ^ p :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right hh' (Nat.sub_lt hp (by decide : 0 < 1)).le)
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hn
  · intro s hs hsp
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    simp only [k, u, Nat.succ_sub_one]
    have ht : m ≤ m * h ^ t := Nat.le_mul_of_pos_right m (pow_pos hh' _)
    have hc : C * (m * h ^ t) ≤ 2 ^ r := calc
      _ ≤ h * (m * h ^ t) := Nat.mul_le_mul_right _ hC
      _ = m * h ^ (t+1) := by ring
      _ ≤ m * h ^ p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh' hsp)
      _ ≤ _ := hcap
    refine ⟨by positivity, ?_, ?_⟩
    · calc
        _ ≤ 2 ^ (m * h ^ t - m) * (2 ^ r) ^ (C * (m * h ^ t)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
        _ = _ := by
          rw [← pow_mul, ← pow_add]
          have hrec : m * h ^ t.succ = m * h ^ t + r * (C * (m * h ^ t)) := by
            rw [Nat.succ_eq_add_one, hh]
            ring
          congr 1
          rw [hrec]
          omega
    · rw [← pow_add, Nat.sub_add_cancel ht]

private theorem pow2_exp (m : ℕ) : ((2 ^ m : ℕ) : ℝ) = Real.exp ((m : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

/-- Simultaneous dimension and row-count choices for every sufficiently
large ambient size n. The number s counts levels from the bottom. -/
theorem exists_dimensions {p C : ℕ} (hp : 0 < p) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ (d : ℕ) (k u : ℕ → ℕ),
      0 < d ∧ Real.exp (c * rate p n) ≤ (d : ℝ) ∧
      u 0 = 1 ∧ u p ^ 2 ≤ n ∧ 2 ^ k p ≤ n ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ p → 0 < k s ∧
        u (s-1) * (C * k s) ^ (C * k s) ≤ u s ∧ u (s-1) * d ≤ 2 ^ k s := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let A := (1 : ℝ) + C + C / Real.log 2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨Real.log 2 / (4 * A ^ p), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 1, tendsto_loglog.eventually_ge_atTop 1,
    (tendsto_rate p).eventually_ge_atTop (4 * A ^ p)] with n hn hx hr
  let x := Real.log (Real.log n)
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos hn'
  -- Choose the integer ratio so Ck(s) fits below 2^r at every level.
  let r := ⌈x / Real.log 2⌉₊
  let h := 1 + C * r
  have hr₁ : x / Real.log 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hr₂ : (r : ℝ) < x / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrpos : 0 < r := Nat.cast_pos.mp ((div_pos hx' h2).trans_le hr₁)
  have hCh : C ≤ h := (Nat.le_mul_of_pos_right C hrpos).trans (Nat.le_add_left _ _)
  have hh : (h : ℝ) ≤ A * x := calc
    _ = 1 + (C : ℝ) * r := by unfold h; push_cast; rfl
    _ ≤ 1 + (C : ℝ) * (x / Real.log 2 + 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hr₂.le (by positivity)) _
    _ = (1 + C) + (C : ℝ) / Real.log 2 * x := by ring
    _ ≤ (1 + C) * x + (C : ℝ) / Real.log 2 * x :=
      add_le_add_left (le_mul_of_one_le_right (by positivity) hx) _
    _ = A * x := by unfold A; ring
  -- Round up the smallest exponent. This costs at most a factor of two.
  let m := ⌈rate p n / (4 * A ^ p)⌉₊
  have hm₀ : 1 ≤ rate p n / (4 * A ^ p) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hr
  have hm₁ : rate p n / (4 * A ^ p) ≤ (m : ℝ) := Nat.le_ceil _
  have hmpos : 0 < m := Nat.cast_pos.mp ((by norm_num : (0 : ℝ) < 1).trans_le (hm₀.trans hm₁))
  have hm₂ : (m : ℝ) ≤ 2 * (rate p n / (4 * A ^ p)) := by
    have hceil : (m : ℝ) < rate p n / (4 * A ^ p) + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans hm₀)
    linarith
  have hbudget : (m : ℝ) * (h : ℝ) ^ p * 2 ≤ Real.log n := calc
    _ ≤ 2 * (rate p n / (4 * A ^ p)) * (A * x) ^ p * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hm₂ (pow_le_pow_left₀ (by positivity) hh p)
        (by positivity) (by linarith)) (by norm_num)
    _ = Real.log n := by
      change 2 * (Real.log n / x ^ p / (4 * A ^ p)) * (A * x) ^ p * 2 = Real.log n
      rw [mul_pow]
      field_simp
      norm_num
  have hcap : m * h ^ p ≤ 2 ^ r := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [pow2_exp]
    push_cast
    calc
      _ ≤ Real.log n := by linarith
      _ = Real.exp x := (Real.exp_log hlog).symm
      _ ≤ _ := Real.exp_le_exp.mpr ((div_le_iff₀ h2).mp hr₁)
  have hfull : 2 ^ (m * h ^ p * 2) ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [pow2_exp]
    push_cast
    calc
      _ ≤ Real.exp (Real.log n) :=
        Real.exp_le_exp.mpr ((mul_le_of_le_one_right (by positivity) h2').trans hbudget)
      _ = _ := Real.exp_log (by positivity)
  obtain ⟨k, u, hu⟩ := integer_schedule hp hmpos hCh rfl hcap hfull
  refine ⟨2 ^ m, k, u, by positivity, ?_, hu⟩
  rw [pow2_exp, Real.exp_le_exp]
  calc
    _ = rate p n / (4 * A ^ p) * Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm₁ h2.le

end Matching
