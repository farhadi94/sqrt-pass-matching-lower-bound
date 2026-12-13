import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Storage for a public clock and a write-only output stream

The clock counts passes and edges within the pass. An output that could
still be a matching needs at most one right label per left label, with an
extra symbol for an unused left label. One additional state records an
irreparable conflict.
-/

namespace Matching
open Filter
noncomputable section

/-- Bits for one symbol taking values from zero through \(n\). -/
def onlineBits (n : ℕ) : ℕ := ⌈Real.log ((n:ℝ)+1) / Real.log 2⌉₊

theorem onlineBits_card (n : ℕ) : n+1 ≤ 2 ^ onlineBits n := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (n:ℝ)+1 ≤ (2:ℝ)^onlineBits n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  exact_mod_cast h

/-- Extra bits for a pass counter, an edge counter, and the output. -/
def onlineOverhead (p n : ℕ) : ℕ :=
  onlineBits p + 2 * onlineBits n + (1 + n * onlineBits n)

theorem onlineOverhead_card (p n : ℕ) :
    (p+1) * (n^2+1) * (1 + (n+1)^n) ≤ 2 ^ onlineOverhead p n := by
  have h := onlineBits_card n
  have hedge : n^2+1 ≤ (2^onlineBits n)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left h 2)
    rw [add_sq,one_pow]
    omega
  have hout : 1 + (n+1)^n ≤ 2 * (2^onlineBits n)^n := by
    have h₁ := Nat.one_le_pow n (n+1) (by omega)
    have h₂ := Nat.pow_le_pow_left h n
    omega
  unfold onlineOverhead
  rw [pow_add, pow_add, pow_add, pow_one, pow_mul', pow_mul']
  exact Nat.mul_le_mul (Nat.mul_le_mul (onlineBits_card p) hedge) hout

private theorem onlineBits_bound {n : ℕ} (hn : 2 ≤ (n:ℝ)) (hl : 1 ≤ Real.log n) :
    (onlineBits n : ℝ) ≤ (2 / Real.log 2 + 1) * Real.log n := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  have hlog : Real.log ((n:ℝ)+1) ≤ 2 * Real.log n := by
    have hsq : (n:ℝ) + 1 ≤ (n:ℝ)^2 := by nlinarith
    have h := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  calc
    _ ≤ Real.log ((n:ℝ)+1) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg h₁ h₂.le)).le
    _ ≤ 2 * Real.log n / Real.log 2 + Real.log n :=
      add_le_add (div_le_div_of_nonneg_right hlog h₂.le) hl
    _ = _ := by ring

/-- The entire overhead is at most a constant times \(n\log n\), for
each fixed pass budget. -/
theorem onlineOverhead_bound (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (onlineOverhead p n : ℝ) ≤ K * n * Real.log n := by
  let L := 2 / Real.log 2 + 1
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(onlineBits p:ℝ)+1+3*L,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2:ℝ),
    ht.eventually_ge_atTop 1] with n hn hl
  have h1 : 1 ≤ (n:ℝ) * Real.log n := one_le_mul_of_one_le_of_one_le (by linarith) hl
  have hmain : ((n:ℝ)+2) * onlineBits n ≤ 3 * n * (L * Real.log n) :=
    mul_le_mul (by linarith) (onlineBits_bound hn hl) (Nat.cast_nonneg _) (by positivity)
  have hconst := le_mul_of_one_le_right (by positivity : 0 ≤ (onlineBits p:ℝ)+1) h1
  unfold onlineOverhead
  push_cast
  linarith only [hconst,hmain]

end
end Matching
