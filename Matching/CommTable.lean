import Matching.CommMoment

/-! Exponential selection bound for an arbitrary finite transcript. -/

namespace Matching.Comm

noncomputable section
open Real

variable {C X Ω R U : Type} [Fintype C] [Fintype X] [Fintype Ω]
  [Fintype R] [Fintype U]

theorem avg_product [DecidableEq C] (f : C → X → ℝ) :
    avg (fun F : C → X => ∏ c, f c (F c)) = ∏ c, avg (f c) := by
  simp only [avg, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow]
  rw [Fintype.prod_sum f]

omit [Fintype C] in
private theorem prod_le_const (s : Finset C) (f : C → ℝ) (d : ℝ)
    (hf : ∀ c, 0 ≤ f c ∧ f c ≤ d) : (∏ c ∈ s, f c) ≤ d ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.prod_insert h, Finset.card_insert_of_notMem h, pow_succ']
    have hd := (hf a).1.trans (hf a).2
    have hprod : 0 ≤ ∏ c ∈ s, f c := Finset.prod_nonneg fun c _ => (hf c).1
    exact mul_le_mul (hf a).2 ih hprod hd

/-- Independence of the table cells turns one-cell bounds into a
product. The test \(g\) here is fixed before inspecting the table. -/
theorem table_moment [Nonempty R] [Nonempty X]
    (e : Ω ≃ (C → X) × R)
    (g : C → X → ℝ) (hg : ∀ c x, g c x = 0 ∨ g c x = 1)
    (u : ℝ) (hu : |u| ≤ 1) :
    avg (fun ω => exp (2*u * ∑ c, (g c ((e ω).1 c) - avg (g c)))) ≤
      exp ((Fintype.card C : ℝ) * u^2) := by
  classical
  let f (c : C) (x : X) := exp (2*u*(g c x - avg (g c)))
  have h : ∀ c, 0 ≤ avg (f c) ∧ avg (f c) ≤ exp (u^2) :=
    fun c => ⟨avg_nonneg fun _ => exp_nonneg _, binary_moment (g c) (hg c) u hu⟩
  simp only [Finset.mul_sum, Real.exp_sum]
  change avg (fun ω => ∏ c, f c ((e ω).1 c)) ≤ _
  rw [avg_equiv_fst e (fun F => ∏ c, f c (F c)), avg_product f, Real.exp_nat_mul]
  simpa only [Finset.card_univ] using prod_le_const Finset.univ (fun c => avg (f c)) _ h

theorem card_mul_avg [Nonempty C] (f : C → ℝ) :
    (Fintype.card C : ℝ) * avg f = ∑ c, f c := by
  rw [avg, mul_div_cancel₀ _ (card_pos C).ne']

/-- Finite transcript bound. Even choosing a separate binary test for every
cell after reading \(B\) bits, the expected advantage over fresh uniform
entries is at most \(\sqrt{B/|C|}\) per cell. -/
theorem selected_tests [Nonempty R] [Nonempty X] [Nonempty C] [Nonempty Ω]
    (e : Ω ≃ (C → X) × R) (T : Ω → U) (B : ℕ)
    (size : Fintype.card U ≤ 2 ^ B)
    (g : U → C → X → ℝ) (hg : ∀ t c x, g t c x = 0 ∨ g t c x = 1) :
    (avg fun ω => avg fun c => g (T ω) c ((e ω).1 c) - avg (g (T ω) c))
      ≤ Real.sqrt ((B : ℝ) / Fintype.card C) := by
  let z (t : U) (ω : Ω) (c : C) := g t c ((e ω).1 c) - avg (g t c)
  let score (t : U) (ω : Ω) := ∑ c, z t ω c
  let n := (Fintype.card C : ℝ)
  let m := avg (fun ω => avg (z (T ω) ω))
  have hn : 0 < n := card_pos C
  have hm : |m| ≤ 1 := by
    have h0 (t : U) (c : C) (x : X) : 0 ≤ g t c x ∧ g t c x ≤ 1 := by
      rcases hg t c x with h|h <;> simp [h]
    have hb (ω : Ω) (c : C) : -1 ≤ z (T ω) ω c ∧ z (T ω) ω c ≤ 1 := by
      dsimp [z]
      have ha := h0 (T ω) c ((e ω).1 c)
      have hb := avg_nonneg fun x => (h0 (T ω) c x).1
      have hc := avg_le fun x => (h0 (T ω) c x).2
      constructor <;> linarith
    exact abs_le.mpr ⟨le_avg fun ω => le_avg fun c => (hb ω c).1,
      avg_le fun ω => avg_le fun c => (hb ω c).2⟩
  have hs : avg (fun ω => score (T ω) ω) = n * m := by
    dsimp [score, n, m]
    rw [← avg_mul]
    exact avg_congr fun ω => (card_mul_avg (z (T ω) ω)).symm
  have hcount : (Fintype.card U : ℝ) ≤ exp B := by
    calc
      (Fintype.card U : ℝ) ≤ (2:ℝ)^B := by exact_mod_cast size
      _ ≤ exp 1 ^ B := pow_le_pow_left₀ (by norm_num) (by
        linarith [Real.add_one_le_exp 1]) _
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have h : exp (2*m * (n*m)) ≤ exp ((B:ℝ) + n*m^2) := by
    calc
      _ = exp (avg (fun ω => 2*m * score (T ω) ω)) := by rw [avg_mul, hs]
      _ ≤ avg (fun ω => exp (2*m * score (T ω) ω)) := exp_avg_le _
      _ ≤ avg (fun ω => ∑ t : U, exp (2*m * score t ω)) := by
        apply avg_mono
        intro ω
        exact Finset.single_le_sum (f := fun t => exp (2*m * score t ω))
          (fun _ _ => exp_nonneg _) (Finset.mem_univ (T ω))
      _ = ∑ t : U, avg (fun ω => exp (2*m * score t ω)) := avg_sum _
      _ ≤ ∑ _t : U, exp (n*m^2) := by
        apply Finset.sum_le_sum
        exact fun t _ => table_moment e (g t) (hg t) m hm
      _ = (Fintype.card U : ℝ) * exp (n*m^2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right hcount (exp_nonneg _)
  have h' := Real.exp_le_exp.mp h
  change m ≤ Real.sqrt ((B:ℝ) / n)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hn]
  linarith

end
end Matching.Comm
