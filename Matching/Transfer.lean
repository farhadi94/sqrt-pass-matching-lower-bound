import Matching.Online
import Matching.DimensionsRate

/-!
# Absorbing the reporting overhead and rescaling the vertex count

The first step halves the exponential constant to absorb the simulation
overhead. The second step compares a bound for vertices per side with
one for the total number of vertices, allowing one isolated vertex.
-/

namespace Matching
open Filter

/-- Free clocks and write-only output preserve the exponential lower
bound after decreasing its constant. -/
theorem transfer {p : ℕ} {ε ρ : ℝ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      Possible p n s ε ρ → (n : ℝ) * Real.exp (c * rate p n) ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      OnlinePossible p n s ε ρ → (n : ℝ) * Real.exp (c * rate p n) ≤ s := by
  obtain ⟨c, hc, hmain⟩ := h
  obtain ⟨K, _, hcost⟩ := onlineOverhead_bound p
  have hc' : 0 < c / 2 := by positivity
  refine ⟨c / 2, hc', ?_⟩
  filter_upwards [hmain, hcost, rate_dominates p hc' 1 K, rate_dominates p hc' 0 2]
    with n hbase hsize hlog htwo
  intro s hs
  let e := Real.exp ((c / 2) * rate p n)
  have he : 0 < e := Real.exp_pos _
  have hK : K * Real.log n < e := by simpa only [pow_one] using hlog
  have hlarge : 2 < e := by simpa only [pow_zero, mul_one] using htwo
  have hov : (onlineOverhead p n : ℝ) ≤ (n : ℝ) * e := calc
    _ ≤ K * n * Real.log n := hsize
    _ = (n : ℝ) * (K * Real.log n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK.le (by positivity)
  have hexp : Real.exp (c * rate p n) = e * e := by
    unfold e
    rw [← Real.exp_add]
    congr 1
    ring
  have hfull := hbase _ (online_to_possible hs)
  rw [Nat.cast_add, hexp] at hfull
  have htwice : 2 * ((n : ℝ) * e) ≤ (n : ℝ) * (e * e) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlarge.le he.le) (by positivity)
  change (n : ℝ) * e ≤ (s : ℝ)
  linarith only [htwice, hov, hfull]

theorem tendsto_half : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (2 * m)] with N hN
  omega

/-- Replacing a total size N by the two equal sides of size floor(N/2)
loses only a constant in the exponent. -/
theorem half_bound (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp ((c / 4) * rate p N) ≤
      ((N / 2 : ℕ) : ℝ) * Real.exp (c * rate p (N / 2)) := by
  have hc' : 0 < c / 4 := by positivity
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6, hlog.eventually_ge_atTop 4,
    rate_dominates p hc' 0 3] with N hN hx hlarge
  let n := N / 2
  have hn : 3 ≤ n := by unfold n; omega
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsize : (N : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show N ≤ 3 * n by unfold n; omega)
  have hsquare : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]
    exact hsize.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hpos.le)
  have hlo : Real.log N ≤ 2 * Real.log n := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : 0 < (N : ℝ)) hsquare
  have hhi : Real.log n ≤ Real.log N :=
    Real.log_le_log hpos (by exact_mod_cast (show n ≤ N by unfold n; omega))
  have h₁ : 1 < Real.log n := by linarith
  have h₂ : 0 < Real.log (Real.log n) := Real.log_pos h₁
  have h₃ : Real.log (Real.log n) ≤ Real.log (Real.log N) :=
    Real.log_le_log (zero_lt_one.trans h₁) hhi
  have hrate : rate p N ≤ 2 * rate p n := calc
    _ ≤ (2 * Real.log n) / (Real.log (Real.log N)) ^ p :=
      div_le_div_of_nonneg_right hlo (pow_nonneg (h₂.le.trans h₃) p)
    _ ≤ (2 * Real.log n) / (Real.log (Real.log n)) ^ p :=
      div_le_div_of_nonneg_left (by linarith) (pow_pos h₂ p) (pow_le_pow_left₀ h₂.le h₃ p)
    _ = _ := mul_div_assoc _ _ _
  let e := Real.exp ((c / 4) * rate p N)
  have he : 3 < e := by simpa only [pow_zero, mul_one] using hlarge
  have hexp : e * e ≤ Real.exp (c * rate p n) := by
    unfold e
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hrate hc.le]
  calc
    _ ≤ 3 * (n : ℝ) * e := mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le
    _ = (n : ℝ) * (3 * e) := by ring
    _ ≤ (n : ℝ) * (e * e) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he.le (Real.exp_pos _).le) hpos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp hpos.le

end Matching
