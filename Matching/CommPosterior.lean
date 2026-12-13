import Matching.CommAvg

/-!
# Finite posterior tests and resampling

The test distinguishing a cell from an independent uniform symbol is chosen
by the sign of each posterior mass difference. We work with sums on fibers.
No conditional probability or measurable-space machinery is needed.
-/

namespace Matching.Comm

noncomputable section

open scoped Classical

variable {Ω U D R X : Type} [Fintype Ω] [Fintype X]

/-- Inputs leading to a given transcript. -/
def fiber (T : Ω → U) (t : U) : Finset Ω :=
  Finset.univ.filter fun x => T x = t

/-- Average on a transcript fiber, with the conventional value zero for
an empty fiber. -/
def post (T : Ω → U) (t : U) (f : Ω → ℝ) : ℝ :=
  (∑ x ∈ fiber T t, f x) / (fiber T t).card

theorem post_const (T : Ω → U) (x : Ω) (b : ℝ) :
    post T (T x) (fun _ => b) = b := by
  have hx : x ∈ fiber T (T x) := by simp [fiber]
  have hpos : 0 < ((fiber T (T x)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,hx⟩)
  rw [post, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

theorem post_mul (T : Ω → U) (t : U) (b : ℝ) (f : Ω → ℝ) :
    post T t (fun x => b * f x) = b * post T t f := by
  simp only [post, ← Finset.mul_sum, mul_div_assoc]

theorem post_sum (T : Ω → U) (t : U) (f : Ω → X → ℝ) :
    post T t (fun x => ∑ v, f x v) = ∑ v, post T t (fun x => f x v) := by
  simp only [post, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Difference between the posterior probability of a single value
and its uniform baseline, on a feasible transcript. -/
def excess (T : Ω → U) (t : U) (F : Ω → X) (v : X) : ℝ :=
  post T t fun x => (if F x = v then 1 else 0) - 1 / Fintype.card X

/-- Optimal binary test for a single cell of the table. -/
def distinguish (T : Ω → U) (t : U) (F : Ω → X) (v : X) : ℝ :=
  if 0 ≤ excess T t F v then 1 else 0

theorem distinguish_binary (T : Ω → U) (t : U) (F : Ω → X) (v : X) :
    distinguish T t F v = 0 ∨ distinguish T t F v = 1 := by
  unfold distinguish
  split <;> simp

/-- Maximum advantage of any test at this transcript. -/
def advantage (T : Ω → U) (t : U) (F : Ω → X) : ℝ :=
  post T t fun x => distinguish T t F (F x) - avg (distinguish T t F)

theorem post_excess (T : Ω → U) (t : U) (F : Ω → X) (g : X → ℝ) :
    post T t (fun x => g (F x) - avg g) = ∑ v, g v * excess T t F v := by
  simp only [excess, ← post_mul]
  rw [← post_sum T t (fun x v => g v * ((if F x = v then 1 else 0) - 1 / Fintype.card X))]
  apply congrArg (post T t)
  funext x
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, avg, div_eq_mul_inv, one_mul]

theorem post_le_advantage (T : Ω → U) (t : U) (F : Ω → X) (g : X → ℝ)
    (hg : ∀ v, 0 ≤ g v ∧ g v ≤ 1) :
    post T t (fun x => g (F x) - avg g) ≤ advantage T t F := by
  unfold advantage
  rw [post_excess, post_excess]
  apply Finset.sum_le_sum
  intro v _
  unfold distinguish
  split
  · exact mul_le_mul_of_nonneg_right (hg v).2 (by assumption)
  · rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hg v).1 (le_of_not_ge (by assumption))

theorem advantage_range (T : Ω → U) (t : U) (F : Ω → X) :
    0 ≤ advantage T t F ∧ advantage T t F ≤ 1 := by
  constructor
  · have h := post_le_advantage T t F (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)
    simpa [post, avg] using h
  · have hd (v : X) : 0 ≤ distinguish T t F v ∧ distinguish T t F v ≤ 1 := by
      rcases distinguish_binary T t F v with h|h <;> simp [h]
    have h := avg_nonneg fun v => (hd v).1
    unfold advantage post
    calc
      _ ≤ (∑ _x ∈ fiber T t, (1:ℝ)) / (fiber T t).card := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum fun x _ => sub_le_self _ h |>.trans (hd (F x)).2
      _ ≤ 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        by_cases hc : ((fiber T t).card : ℝ) = 0
        · simp [hc]
        · simp [hc]

theorem post_as_sum (T : Ω → U) (x : Ω) (f : Ω → ℝ) :
    post T (T x) f =
    ∑ y, if T x = T y then f y / (fiber T (T x)).card else 0 := by
  unfold post
  rw [div_eq_mul_inv, Finset.sum_mul]
  unfold fiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  simp only [eq_comm, div_eq_mul_inv]

/-- On a pair of transcript-compatible inputs, exchange only the first
coordinate of the product decomposition. On other pairs, do nothing. -/
def exchange (e : Ω ≃ D × R) (T : Ω → U) (z : Ω × Ω) : Ω × Ω :=
  if T z.1 = T z.2 then (swapIn e z.1 z.2, swapIn e z.2 z.1) else z

omit [Fintype Ω] in
theorem exchange_involutive (e : Ω ≃ D × R) (T : Ω → U)
    (keepT : ∀ x y, T x = T y → T (swapIn e x y) = T x) :
    Function.Involutive (exchange e T) := by
  rintro ⟨x,y⟩
  by_cases h : T x = T y
  · have h' := keepT x y h
    have h'' := keepT y x h.symm
    simp only [exchange, ite_eq_left h, h', h'']
    simp [swapIn]
  · simp [exchange,h]

/-- Resampling the table from the same transcript fiber does not change an
average if the rest of the test is invariant under compatible exchanges.
The proof permutes ordered pairs of uniform inputs. -/
theorem resample (e : Ω ≃ D × R) (T : Ω → U)
    (keepT : ∀ x y, T x = T y → T (swapIn e x y) = T x)
    (g : Ω → D → ℝ)
    (keepG : ∀ x y, T x = T y → ∀ d, g (swapIn e x y) d = g x d) :
    avg (fun x => g x (e x).1) =
    avg (fun x => post T (T x) (fun y => g x (e y).1)) := by
  let K (z : Ω × Ω) := if T z.1 = T z.2
    then g z.1 (e z.1).1 / (fiber T (T z.1)).card else 0
  let L (z : Ω × Ω) := if T z.1 = T z.2
    then g z.1 (e z.2).1 / (fiber T (T z.1)).card else 0
  have happ : (fun z => K (exchange e T z)) = L := by
    funext ⟨x,y⟩
    by_cases h : T x = T y
    · simp only [K,L,exchange, ite_eq_left h, keepT x y h, keepT y x h.symm, keepG x y h]
      simp [swapIn]
    · simp [K,L,exchange,h]
  have hsum : (∑ z, L z) = ∑ z, K z := by
    rw [← happ]
    exact Equiv.sum_comp ((exchange_involutive e T keepT).toPerm _) K
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  calc
    _ = avg (fun x => post T (T x) (fun _ => g x (e x).1)) :=
      avg_congr fun x => (post_const T x _).symm
    _ = _ := by
      simp only [avg, post_as_sum]
      exact congrArg (fun v : ℝ => v / (Fintype.card Ω:ℝ)) hsum.symm

end
end Matching.Comm
