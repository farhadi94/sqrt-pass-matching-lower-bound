import Matching.CommPosterior
import Matching.CommTable

/-!
# Communication lower bound for shared independent tables

* The initial selector is uniform even conditioned on the first transcript.
* Each successive table costs at most the square root of the ratio of
  transcript bits to table cells.
* Any decoder making many correct claims yields a distinguishing test.

The explicit swap hypotheses in the transition are consequences of the order
of the protocol turns. They let this file apply to any encoding of a prefix.
-/

namespace Matching.Comm

noncomputable section
open scoped Classical

variable {Ω U V D A L W I K C R : Type}
  [Fintype Ω] [Fintype U] [Fintype A] [Fintype L] [Fintype W]
  [Fintype I] [Fintype K] [Fintype C] [Fintype R]

omit [Fintype U] in
/-- An independent first selector gives zero advantage. -/
theorem root [Nonempty R] (T : Ω → U) (J : Ω → W → I) (e : Ω ≃ I × R)
    (keepT : ∀ x y, T (swapIn e x y) = T x)
    (lookup : ∀ x w, J x w = (e x).1) :
    BiasLE T J 0 := by
  intro g _
  let h (x : Ω) (i : I) := avg fun w => g (T x) w i
  have he := resample e (fun _ => ()) (fun _ _ _ => rfl) h
    (by intro x y _ i; simp [h,keepT])
  rw [add_zero]
  apply le_of_eq
  simp only [lookup]
  refine he.trans (avg_congr fun x => ?_)
  have hu (f : Ω → ℝ) : post (fun _ => ()) () f = avg f := by
    simp [post,fiber,avg]
  rw [hu, avg_equiv_fst e (h x)]
  exact avg_comm fun i w => g (T x) w i

/-- Average optimal posterior advantage for all cells jointly, even when
the transcript was chosen adaptively. -/
theorem avg_advantage [Nonempty Ω] [Nonempty C] [Nonempty K] [Nonempty R]
    (e : Ω ≃ (C → K) × R) (T : Ω → U) (B : ℕ)
    (size : Fintype.card U ≤ 2 ^ B)
    (keepT : ∀ x y, T x = T y → T (swapIn e x y) = T x) :
    (avg fun x => avg fun c => advantage T (T x) (fun y => (e y).1 c)) ≤
      Real.sqrt ((B:ℝ) / Fintype.card C) := by
  let f (t : U) (c : C) := distinguish T t (fun y => (e y).1 c)
  have hb : ∀ t c v, f t c v = 0 ∨ f t c v = 1 :=
    fun t c v => distinguish_binary T t _ v
  apply le_trans _ (selected_tests e T B size f hb)
  apply le_of_eq
  rw [avg_comm, avg_comm (fun x c => f (T x) c ((e x).1 c) - avg (f (T x) c))]
  apply avg_congr
  intro c
  symm
  exact resample e T keepT (fun x d => f (T x) c (d c) - avg (f (T x) c))
    (by intro x y h d; rw [keepT x y h])

omit [Fintype U] [Fintype C] [Fintype R] in
/-- The test may use any other data invariant under table replacement on
a transcript fiber, including the selected cell itself. -/
theorem lookup_le_advantage (e : Ω ≃ (C → K) × R) (T : Ω → U) (c : Ω → C)
    (keepT : ∀ x y, T x = T y → T (swapIn e x y) = T x)
    (keepC : ∀ x y, T x = T y → c (swapIn e x y) = c x)
    (f : Ω → K → ℝ)
    (keepF : ∀ x y, T x = T y → f (swapIn e x y) = f x)
    (hf : ∀ x v, 0 ≤ f x v ∧ f x v ≤ 1) :
    (avg fun x => f x ((e x).1 (c x)) - avg (f x)) ≤
    (avg fun x => advantage T (T x) (fun y => (e y).1 (c x))) := by
  let g (x : Ω) (d : C → K) := f x (d (c x)) - avg (f x)
  have hg : ∀ x y, T x = T y → ∀ d, g (swapIn e x y) d = g x d := by
    intro x y h d
    simp [g,keepC x y h,keepF x y h]
  apply (resample e T keepT g hg).trans_le
  exact avg_mono fun x => post_le_advantage T (T x) _ (f x) (hf x)

/-- A transition through an independent table. The address equivalence
separates the prefix indexing the table from the unused suffix. -/
theorem step [Nonempty Ω] [Nonempty A] [Nonempty I] [Nonempty K]
    [Nonempty L] [Nonempty R]
    (T : Ω → U) (S : Ω → V) (J : Ω → W → I) (J' : Ω → W → K)
    (e : Ω ≃ (A × I → K) × R) (a : W ≃ A × L) (B : ℕ) (δ : ℝ)
    (size : Fintype.card U ≤ 2 ^ B)
    (keepT : ∀ x y, T x = T y → T (swapIn e x y) = T x)
    (keepS : ∀ x y, T x = T y → S (swapIn e x y) = S x)
    (keepJ : ∀ x y w, J (swapIn e x y) w = J x w)
    (lookup : ∀ x w, J' x w = (e x).1 ((a w).1, J x w))
    (prev : BiasLE T J δ) :
    BiasLE S J' (δ + Real.sqrt ((B:ℝ) / ((Fintype.card A:ℝ) * Fintype.card I))) := by
  intro g hg
  let d (t : U) (c : A × I) := advantage T t fun y => (e y).1 c
  let D (t : U) (w : W) (i : I) := d t ((a w).1, i)
  have hD : ∀ t w i, 0 ≤ D t w i ∧ D t w i ≤ 1 :=
    fun t w i => advantage_range T t _
  have ha : (avg fun x => avg fun w => g (S x) w (J' x w)) -
      (avg fun x => avg fun w => avg (g (S x) w)) ≤
      (avg fun x => avg fun w => D (T x) w (J x w)) := by
    simp only [← avg_sub, lookup]
    rw [avg_comm, avg_comm (fun x w => D (T x) w (J x w))]
    apply avg_mono
    intro w
    exact lookup_le_advantage e T (fun x => ((a w).1, J x w)) keepT
      (by intro x y _; rw [keepJ]) (fun x => g (S x) w)
      (by intro x y h; rw [keepS x y h]) (fun x => hg (S x) w)
  have hc : (avg fun x => avg fun w => avg (D (T x) w)) ≤
      Real.sqrt ((B:ℝ) / ((Fintype.card A:ℝ) * Fintype.card I)) := by
    have h := avg_advantage e T B size keepT
    rw [Fintype.card_prod, Nat.cast_mul] at h
    apply le_trans _ h
    apply le_of_eq
    apply avg_congr
    intro x
    exact (avg_equiv_fst a (fun u => avg fun i => d (T x) (u,i))).trans
      (avg_prod (d (T x))).symm
  rw [← sub_le_iff_le_add']
  exact ha.trans ((prev D hD).trans (by rw [add_comm]; exact add_le_add_right hc δ))

/-- Uniform probability of a finite set of addresses. -/
theorem avg_mem (s : Finset W) :
    (avg fun w => if w ∈ s then (1:ℝ) else 0) =
      (s.card:ℝ) / Fintype.card W := by
  simp only [avg, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

omit [Fintype U] in
/-- On any successful input, test exactly \(k\) claims, discarding any
excess. This keeps the uniform baseline at most \(k/(|W||I|)\) on every
input, even when decoding fails. -/
theorem recovery [Nonempty Ω] [Nonempty I]
    (T : Ω → U) (J : Ω → W → I) (claim : U → W → Option I)
    (k : ℕ) (ρ δ : ℝ) (bias : BiasLE T J δ)
    (success : ρ ≤ prob fun ω => Good k (claim (T ω)) (J ω)) :
    (ρ - 1/(Fintype.card I:ℝ)) * k / Fintype.card W ≤ δ := by
  let D (t : U) := Finset.univ.filter fun w => (claim t w).isSome
  have chooseA (t : U) : ∃ s : Finset W, s ⊆ D t ∧ s.card = min k (D t).card :=
    Finset.exists_subset_card_eq (min_le_right k (D t).card)
  obtain ⟨A, hA⟩ := Classical.axiomOfChoice chooseA
  let v (t : U) (w : W) := (claim t w).getD (Classical.choice inferInstance)
  let g (t : U) (w : W) (i : I) : ℝ :=
    if w ∈ A t then (if i = v t w then 1 else 0) else 0
  have hg (t : U) (w : W) (i : I) : 0 ≤ g t w i ∧ g t w i ≤ 1 := by
    unfold g
    split_ifs <;> simp
  let r := (k:ℝ) / Fintype.card W
  let b := 1 / (Fintype.card I:ℝ)
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hb : 0 ≤ b := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have base (t : U) : (avg fun w => avg (g t w)) ≤ r * b := by
    calc
      _ = avg (fun w => (if w ∈ A t then (1:ℝ) else 0) * b) := by
        apply avg_congr
        intro w
        by_cases h : w ∈ A t <;> simp [g,avg,h,b]
      _ = ((A t).card:ℝ) / Fintype.card W * b := by rw [avg_mul', avg_mem]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hb
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact Nat.cast_le.mpr ((hA t).2.trans_le (min_le_left _ _))
  let P (ω : Ω) := Good k (claim (T ω)) (J ω)
  have actual (ω : Ω) :
      (if P ω then (1:ℝ) else 0) * r ≤ avg (fun w => g (T ω) w (J ω w)) := by
    by_cases h : P ω
    · have hsize : (A (T ω)).card = k :=
        (hA (T ω)).2.trans (min_eq_left h.1)
      rw [ite_eq_left h,one_mul]
      apply le_of_eq
      symm
      calc
        _ = avg (fun w => if w ∈ A (T ω) then (1:ℝ) else 0) := by
          apply avg_congr
          intro w
          by_cases hw : w ∈ A (T ω)
          · have hw' := (hA (T ω)).1 hw
            obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hw').2
            simp [g,hw,v,hz,h.2 w z hz]
          · simp [g,hw]
        _ = r := by rw [avg_mem,hsize]
    · rw [ite_eq_right h,zero_mul]
      exact avg_nonneg fun w => (hg (T ω) w (J ω w)).1
  have hreal : ρ*r ≤ (avg fun ω => avg fun w => g (T ω) w (J ω w)) := by
    apply (mul_le_mul_of_nonneg_right success hr).trans
    unfold prob
    rw [← avg_mul']
    exact avg_mono actual
  have hjoint : ρ*r ≤ r*b + δ :=
    hreal.trans ((bias g hg).trans (add_le_add_left (avg_le fun ω => base (T ω)) δ))
  rw [mul_div_assoc]
  change (ρ - b) * r ≤ δ
  linarith

end
end Matching.Comm
