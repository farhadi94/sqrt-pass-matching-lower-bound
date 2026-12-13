import Matching.CommBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Elementary rules for normalized finite sums. -/

namespace Matching.Comm

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem card_pos (X : Type) [Fintype X] [Nonempty X] :
    0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := by
  rw [funext h]

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_const [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a := by
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a (card_pos X).ne'

theorem avg_nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

theorem avg_le [Nonempty X] {f : X → ℝ} {a : ℝ} (hf : ∀ x, f x ≤ a) : avg f ≤ a :=
  (avg_mono hf).trans_eq (avg_const a)

theorem le_avg [Nonempty X] {f : X → ℝ} {a : ℝ} (hf : ∀ x, a ≤ f x) : a ≤ avg f :=
  (avg_const a).symm.trans_le (avg_mono hf)

theorem avg_add (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (f g : X → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul (b : ℝ) (f : X → ℝ) :
    avg (fun x => b * f x) = b * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_mul' (f : X → ℝ) (b : ℝ) :
    avg (fun x => f x * b) = avg f * b := by
  simp only [avg, ← Finset.sum_mul, div_eq_mul_inv]
  ring

theorem avg_div (f : X → ℝ) (b : ℝ) :
    avg (fun x => f x / b) = avg f / b := by
  simp only [div_eq_mul_inv, avg_mul']

theorem avg_sum (f : X → Y → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem avg_comm (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem avg_equiv (e : X ≃ Y) (f : Y → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  rw [avg, avg, e.sum_comp f, Fintype.card_congr e]

theorem avg_prod (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev, mul_assoc]

theorem avg_fst [Nonempty Y] (f : X → ℝ) :
    avg (fun p : X × Y => f p.1) = avg f := by
  rw [avg_prod]
  simp only [avg_const]

theorem avg_snd [Nonempty X] (f : Y → ℝ) :
    avg (fun p : X × Y => f p.2) = avg f := by
  rw [avg_prod]
  simp only [avg_const]

theorem avg_equiv_fst {Ω : Type} [Fintype Ω] [Nonempty Y]
    (e : Ω ≃ X × Y) (f : X → ℝ) :
    avg (fun ω => f (e ω).1) = avg f := by
  exact (avg_equiv e fun p => f p.1).trans (avg_fst f)

end
end Matching.Comm
