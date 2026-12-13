import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Packing sign vectors for the port construction

Averaging exponentials over all Boolean words gives a deterministic proof
that one more vector can always be added. The exponential weight accounts
for both signs of each correlation. The dimension is linear in k for
fixed remaining depth s and inverse guard width g.
-/

namespace Matching.PortConstruction

abbrev Word (d : ℕ) := Fin d → Bool

def sign (b : Bool) : ℤ := if b then 1 else -1

def cross {d : ℕ} (v w : Word d) : ℤ := ∑ i, sign (v i) * sign (w i)

theorem cross_self {d : ℕ} (v : Word d) : cross v v = (d : ℤ) := by
  have h (i : Fin d) : sign (v i) * sign (v i) = 1 := by cases h : v i <;> simp [sign]
  simp [cross, h]

theorem cross_comm {d : ℕ} (v w : Word d) : cross v w = cross w v := by
  simp [cross, mul_comm]

private theorem exp_pair {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x + Real.exp (-x) ≤ 2 * Real.exp (x ^ 2) := by
  have h₁ := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hx)
  have h₂ := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x := -x) (by simpa using hx))
  linarith [Real.add_one_le_exp (x ^ 2)]

private theorem moment {x : ℝ} (hx : |x| ≤ 1) {d : ℕ} (v : Word d) :
    (∑ w : Word d, Real.exp (x * (cross v w : ℝ))) ≤
      2 ^ d * Real.exp ((d : ℝ) * x ^ 2) := by
  let f (i : Fin d) (b : Bool) := Real.exp (x * ((sign (v i) * sign b : ℤ) : ℝ))
  have hexp (w : Word d) : Real.exp (x * (cross v w : ℝ)) = ∏ i, f i (w i) := by
    simp only [cross, Int.cast_sum, Finset.mul_sum, Real.exp_sum, f]
  have hf (i : Fin d) : ∑ b, f i b = Real.exp x + Real.exp (-x) := by
    rw [Fintype.sum_bool]
    cases hi : v i <;> simp [f, sign, hi, add_comm]
  simp only [hexp]
  rw [← Fintype.prod_sum f]
  simp only [hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (exp_pair hx) d

private theorem capacity {n k : ℕ} (hn : n < 2 ^ k) (hk : 0 < k) :
    (n : ℝ) * (2 * Real.exp (4 * (k : ℝ))) < Real.exp (8 * (k : ℝ)) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : (n : ℝ) < Real.exp k := calc
    (n : ℝ) < 2 ^ k := by exact_mod_cast hn
    _ ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h1 k
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
  have h3 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    _ < Real.exp k * (Real.exp 1 * Real.exp (4 * (k : ℝ))) :=
      mul_lt_mul_of_lt_of_le_of_pos_of_nonneg h2
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith

private theorem next_word {k n d : ℕ} {x : ℝ} (hn : n < 2 ^ k) (hk : 0 < k)
    (hx : |x| ≤ 1) (hd : (d : ℝ) * x ^ 2 = 4 * k) (v : Fin n → Word d) :
    ∃ w : Word d, ∀ j, |x * (cross (v j) w : ℝ)| < 8 * k := by
  let f (w : Word d) (j : Fin n) :=
    Real.exp (x * (cross (v j) w : ℝ)) + Real.exp (-x * (cross (v j) w : ℝ))
  have hm (j : Fin n) : ∑ w, f w j ≤
      2 ^ d * (2 * Real.exp (4 * (k : ℝ))) := by
    unfold f
    rw [Finset.sum_add_distrib]
    have hp := moment hx (v j)
    have hq := moment (x := -x) (by simpa using hx) (v j)
    rw [neg_sq, hd] at hq
    rw [hd] at hp
    linarith
  have havg : (∑ w, ∑ j, f w j) < ∑ _ : Word d, Real.exp (8 * (k : ℝ)) := by
    rw [Finset.sum_comm]
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => hm j)) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Word, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (capacity hn hk) (by positivity)
  obtain ⟨w, _, hw⟩ := Finset.exists_lt_of_sum_lt havg
  refine ⟨w, fun j => ?_⟩
  have hfj : f w j < Real.exp (8 * (k : ℝ)) :=
    lt_of_le_of_lt (Finset.single_le_sum (f := f w)
      (fun _ _ => by unfold f; positivity) (Finset.mem_univ j)) hw
  unfold f at hfj
  rw [neg_mul] at hfj
  rw [abs_lt]
  constructor
  · exact neg_lt.mp (Real.exp_lt_exp.mp ((le_add_of_nonneg_left (Real.exp_pos _).le).trans_lt hfj))
  · exact Real.exp_lt_exp.mp ((le_add_of_nonneg_right (Real.exp_pos _).le).trans_lt hfj)

def guardWidth (s g k : ℕ) : ℕ := 64 * s ^ 2 * g * k

def dimension (s g k : ℕ) : ℕ := g * guardWidth s g k

/-- Distinct rows have small integer correlations. Multiplying by 2s pays for
the largest translation used by either port of a row. -/
theorem packing {s g k d : ℕ} (hs : 0 < s) (hg : 0 < g) (hk : 0 < k)
    (hd : d = dimension s g k) :
    ∃ v : Fin (2 ^ k) → Word d,
      ∀ i j, i ≠ j → 2 * (s : ℤ) * |cross (v i) (v j)| < (guardWidth s g k : ℤ) := by
  let x := (1 : ℝ) / (4 * s * g)
  have hsg : (0 : ℝ) < 4 * s * g := by positivity
  have hx : |x| ≤ 1 := by
    rw [abs_of_pos (show 0 < x by unfold x; positivity)]
    unfold x
    rw [div_le_iff₀ hsg]
    have h₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
    have h₂ : 1 ≤ (g : ℝ) := by exact_mod_cast hg
    nlinarith
  have hx2 : (d : ℝ) * x ^ 2 = 4 * k := by
    rw [hd]
    unfold x dimension guardWidth
    push_cast
    field_simp
    ring
  have convert_bound (z : ℤ) (h : |x * (z : ℝ)| < 8 * k) :
      2 * (s : ℤ) * |z| < (guardWidth s g k : ℤ) := by
    rw [abs_mul, abs_of_pos (show 0 < x by unfold x; positivity)] at h
    unfold x at h
    rw [one_div, inv_mul_lt_iff₀ hsg] at h
    have h' : 2 * (s : ℝ) * |(z : ℝ)| < (guardWidth s g k : ℝ) := calc
      _ < 2 * (s : ℝ) * (4 * s * g * (8 * k)) := mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := by unfold guardWidth; push_cast; ring
    exact_mod_cast h'
  suffices aux : ∀ n ≤ 2 ^ k, ∃ v : Fin n → Word d,
      ∀ i j, i ≠ j → 2 * (s : ℤ) * |cross (v i) (v j)| < (guardWidth s g k : ℤ) from
    aux _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro hn
    obtain ⟨v, hv⟩ := ih (by omega)
    obtain ⟨w, hw⟩ := next_word (show n < 2 ^ k by omega) hk hx hx2 v
    refine ⟨Fin.cons w v, ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · intro _
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [cross_comm]
      exact convert_bound _ (hw _)
    · intro _
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact convert_bound _ (hw _)
    · intro h
      simp only [Fin.cons_succ]
      exact hv _ _ (fun he => h (congrArg Fin.succ he))

end Matching.PortConstruction
