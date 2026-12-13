import Matching.CommAvg
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The one-table estimate

A transcript selects one of at most \(2^B\) systems of binary tests,
one test per cell of an independent uniform table.  Its expected mean
advantage is at most \(\sqrt{B/\#\mathrm{cells}}\). We use exponential
moments and explicit finite products in place of an entropy API.
-/

namespace Matching.Comm

noncomputable section
open Real

variable {X : Type} [Fintype X] [Nonempty X]

/-- The exponential of a uniform average is bounded by the average
exponential. Here the tangent inequality suffices. -/
theorem exp_avg_le (f : X → ℝ) :
    exp (avg f) ≤ avg (fun x => exp (f x)) := by
  have h : (1 : ℝ) ≤ avg (fun x => exp (f x) / exp (avg f)) := by
    calc
      (1 : ℝ) = avg (fun x => (f x - avg f) + 1) := by
        rw [avg_add, avg_sub, avg_const, avg_const]
        ring
      _ ≤ _ := avg_mono fun x => by
        rw [← Real.exp_sub]
        exact Real.add_one_le_exp _
  rw [avg_div] at h
  simpa using (le_div_iff₀ (Real.exp_pos _)).mp h

/-- A local bound on the squared hyperbolic cosine. Only \(|x|\le 1\)
is needed. The fourth-order remainder in the symmetrized series is
at most \(5x^4/96\), which is below \(x^4/16\). -/
theorem symm_exp_sq_le (x : ℝ) (hx : |x| ≤ 1) :
    ((exp x + exp (-x)) / 2)^2 ≤ exp (x^2) := by
  have aux (t : ℝ) (ht : |t| ≤ 1) :
      exp t ≤ 1 + t + t^2/2 + t^3/6 + t^4 * (5/96) := by
    have h := (abs_le.mp (Real.exp_bound ht (n := 4) (by decide))).2
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ t^4)] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h : (exp x + exp (-x))/2 ≤ exp (x^2 / 2) := by
    calc
      _ ≤ (1 + x^2/4)^2 := by
        linarith [aux x hx, aux (-x) (by simpa using hx), show 0 ≤ x^4 by positivity]
      _ ≤ (exp (x^2/4))^2 := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [add_comm] using Real.add_one_le_exp (x^2/4)
      _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (exp (x^2 / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring

/-- Exponential moment of a centered binary test. -/
theorem binary_moment (f : X → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (u : ℝ) (hu : |u| ≤ 1) :
    avg (fun x => exp (2*u * (f x - avg f))) ≤ exp (u^2) := by
  let p := avg f
  let M := fun a : ℝ => avg (fun x => exp (a * (f x - p)))
  have M_ge (a : ℝ) : 1 ≤ M a := by
    have h := exp_avg_le fun x => a * (f x - p)
    rw [avg_mul, avg_sub, avg_const, show avg f = p from rfl,
      sub_self, mul_zero, Real.exp_zero] at h
    exact h
  have M_eq (a : ℝ) : M a = (1 - p + p * exp a) * exp (-(a*p)) := by
    calc
      M a = avg (fun x => (1 - f x + f x * exp a) * exp (-(a*p))) := by
        apply avg_congr
        intro x
        rw [mul_sub, sub_eq_add_neg, Real.exp_add]
        rcases hf x with h|h <;> simp [h]
      _ = _ := by
        rw [avg_mul', avg_add, avg_sub, avg_const, avg_mul']
  have hprod : exp u * exp (-u) = 1 := by rw [← Real.exp_add]; simp
  calc
    M (2*u) ≤ M (2*u) * M (-(2*u)) :=
      le_mul_of_one_le_right (le_trans zero_le_one (M_ge _)) (M_ge _)
    _ = 1 + p*(1-p) * (exp u - exp (-u))^2 := by
      rw [M_eq, M_eq]
      rw [mul_mul_mul_comm, ← Real.exp_add (-(2*u*p))]
      rw [show -(2*u*p) + -(-(2*u)*p) = 0 by ring, Real.exp_zero, mul_one,
          show 2*u = u+u by ring, show -(u+u) = -u + -u by ring,
          Real.exp_add, Real.exp_add]
      linear_combination (p^2 * (exp u * exp (-u) + 1) + 2*p*(1-p)) * hprod
    _ ≤ 1 + (1/4) * (exp u - exp (-u))^2 := by
      have hp : p*(1-p) ≤ 1/4 := by linarith [sq_nonneg (p - 1/2)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) _
    _ = ((exp u + exp (-u))/2)^2 := by linarith
    _ ≤ _ := symm_exp_sq_le u hu

end
end Matching.Comm
