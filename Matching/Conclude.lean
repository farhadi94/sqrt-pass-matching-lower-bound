import Matching.DimensionsRate
import Matching.Schedule
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a finite communication inequality to a space lower bound

The rounding loss uses at most one unscaled copy. Its size is \(o(n)\)
uniformly over all choices of \(m\) with \(m^2\le n\). A constant gap
therefore remains in the recovery test. Squaring the communication
bound leaves a linear dependence on the number of cells per address.
-/

namespace Matching

open Filter

/-- A fixed multiple of any \(m\le\sqrt n\) eventually fits in \(n\). -/
theorem eventual_small (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m^2 ≤ n → (m:ℝ)*C ≤ n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C^2)] with n hn
  intro m hm
  have hm' : (m:ℝ)^2 ≤ n := by exact_mod_cast hm
  by_contra! h
  have hs : (n:ℝ)^2 < ((m:ℝ)*C)^2 :=
    pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by decide)
  rw [mul_pow, sq (n:ℝ)] at hs
  exact hs.not_ge (mul_le_mul hm' hn (pow_nonneg hC.le _) (Nat.cast_nonneg _))

/-- Increasing the per-address cost from \(C\) to \(F>C\) absorbs
the final partial copy. -/
private theorem absorb_tail {m n M C F : ℝ}
    (hC : 0 < C) (hF : C < F) (hpad : n < M*C + m*C)
    (hsmall : m*(C*F/(F-C)) ≤ n) : n < M*F := by
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hF)] at hsmall
  apply lt_of_mul_lt_mul_right _ hC.le
  linarith only [hsmall, mul_lt_mul_of_pos_right hpad (hC.trans hF)]

private theorem ceiling_bound {B n M F R ε q γ : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hq : 0 < q) (hγ : 0 < γ)
    (hn : n ≤ M*F) (hB : B = M*R) :
    γ * ((R - ε * F) / q) ≤ γ * (↑⌈(B - ε*n) / q⌉₊:ℝ) / M := by
  apply (le_div_iff₀ hM).mpr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hγ.le
  apply le_trans _ (Nat.le_ceil _)
  rw [div_mul_eq_mul_div, hB]
  apply div_le_div_of_nonneg_right _ hq.le
  linarith only [mul_le_mul_of_nonneg_left hn hε.le]

private theorem square_bound {n M d P Y F b : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hY : 0 < Y) (hF : 0 < F)
    (hb : 0 ≤ b) (hn : n ≤ M*F)
    (h : Y ≤ P * Real.sqrt (b / (M*d))) :
    Y^2 * n * d ≤ F * P^2 * b := by
  have hs := pow_le_pow_left₀ hY.le h 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
    le_div_iff₀ (by positivity)] at hs
  calc
    _ ≤ Y^2 * (M*F) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) hd.le
    _ = F * (Y^2 * (M*d)) := by ring
    _ ≤ F * (P^2 * b) := mul_le_mul_of_nonneg_left hs hF.le
    _ = _ := by ring

private theorem space_of_cells {s n a Y H z d : ℝ}
    (hn : 0 < n) (ha : 0 ≤ a) (hY : 0 < Y) (hH : 0 < H)
    (hz : 1 ≤ z) (hd : z^2 ≤ d) (hlarge : H * (a+1) / Y^2 < z)
    (hbound : Y^2 * n * d ≤ H * (s*a+n)) : n*z ≤ s := by
  by_contra! h
  have htop : H * (s*a+n) ≤ H * (a+1) * (n*z) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hH.le
    linarith only [mul_le_mul_of_nonneg_right h.le ha, le_mul_of_one_le_right hn.le hz]
  have hlo : H * (a+1) * (n*z) < Y^2 * n * d := by
    calc
      _ < (z * Y^2) * (n*z) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ (pow_pos hY _)).mp hlarge)
          (mul_pos hn (zero_lt_one.trans_le hz))
      _ = Y^2 * n * z^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  exact hlo.not_ge (hbound.trans htop)

/-- The finite communication inequality forces superlinear space for
every sufficiently large number of vertices per side. -/
theorem conclude (p q : ℕ) (C R ε ρ c : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hC : 0 < C) (hR : 0 < R) (hε : 0 < ε)
    (hgap : ε * C < R) (hρ : 1 / (q:ℝ) < ρ) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ (s d M m B : ℕ), m^2 ≤ n →
      Real.exp (c * rate p n) ≤ d → (M:ℝ)*C ≤ n → (n:ℝ) < (M:ℝ)*C+(m:ℝ)*C →
      (B:ℝ) = (M:ℝ)*R →
      (ρ - 1/(q:ℝ)) * (↑⌈((B:ℝ)-ε*n)/q⌉₊:ℝ) / M ≤
        (p:ℝ) * Real.sqrt (((s * Schedule.cap p + n:ℕ):ℝ) / ((M:ℝ)*d)) →
      (n:ℝ)*Real.exp (b*rate p n) ≤ s := by
  let F := (R + ε*C) / (2*ε)
  have hF : 0 < F := by unfold F; positivity
  have hCF : C < F := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*ε)).mpr
    linarith only [hgap]
  have hmargin : 0 < R - ε*F := by
    rw [sub_pos, ← lt_div_iff₀' hε]
    unfold F
    rw [div_lt_div_iff₀ (by positivity) hε]
    linarith only [mul_lt_mul_of_pos_right hgap hε]
  let Y := (ρ - 1/(q:ℝ)) * ((R - ε*F) / q)
  let H := F * (p:ℝ)^2
  let A := (Schedule.cap p:ℝ)
  have hY : 0 < Y := mul_pos (sub_pos.mpr hρ) (div_pos hmargin (Nat.cast_pos.mpr hq))
  have hH : 0 < H := mul_pos hF (pow_pos (Nat.cast_pos.mpr hp) _)
  have hK : 0 < C*F/(F-C) := div_pos (mul_pos hC hF) (sub_pos.mpr hCF)
  have hhalf : 0 < c/2 := by positivity
  refine ⟨c/2,hhalf,?_⟩
  filter_upwards [eventually_gt_atTop 0, eventual_small _ hK,
    rate_dominates p hhalf 0 1, rate_dominates p hhalf 0 (H*(A+1)/Y^2)]
    with n hn hsm hz hlarge
  intro s d M m B hm hd _hfit hpad hB htest
  simp only [pow_zero,mul_one] at hz hlarge
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht := absorb_tail hC hCF hpad (hsm m hm)
  have hM : 0 < (M:ℝ) := by
    apply lt_of_mul_lt_mul_right _ hF.le
    rw [zero_mul]
    exact hn'.trans ht
  have hd' : 0 < (d:ℝ) := (Real.exp_pos _).trans_le hd
  have hsq : Real.exp (c/2*rate p n)^2 ≤ d := by
    rw [sq, ← Real.exp_add, show c/2*rate p n + c/2*rate p n = c*rate p n by ring]
    exact hd
  have hy := ceiling_bound hM hε (Nat.cast_pos.mpr hq) (sub_pos.mpr hρ) ht.le hB
  have hb := square_bound hM hd' hY hF (Nat.cast_nonneg _) ht.le (hy.trans htest)
  rw [Nat.cast_add, Nat.cast_mul] at hb
  exact space_of_cells hn' (Nat.cast_nonneg _) hY hH hz.le hsq hlarge hb

end Matching
