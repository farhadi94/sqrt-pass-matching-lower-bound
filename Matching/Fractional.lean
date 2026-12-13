import Matching.Passes
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Algorithms that output a fractional matching

A fractional matching of a bipartite graph assigns nonnegative weights to
the edges so that the weights at every vertex add up to at most one. Its
support contains an ordinary matching of at least the same size. An
algorithm that outputs a fractional matching at the end can therefore
output this matching instead, with the same memory and the same passes.
Both lower bounds carry over without any loss.
-/

namespace Matching
open Graph MeasureTheory Filter
open scoped Classical
noncomputable section

/-- A fractional matching supported on the pairs in H. -/
structure IsFractional {U : Type} [Fintype U] (H : Finset (Edge U)) (w : U → U → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ w u v
  support : ∀ u v, w u v ≠ 0 → (u,v) ∈ H
  left : ∀ u, ∑ v, w u v ≤ 1
  right : ∀ v, ∑ u, w u v ≤ 1

/-- The support of a fractional matching contains a matching that is at
least as large. This is Hall's theorem with D extra vertices on the
right, where D is the integer part of the total slack on the left. -/
theorem IsFractional.round {U : Type} [Fintype U] {H : Finset (Edge U)} {w : U → U → ℝ}
    (h : IsFractional H w) :
    ∃ Q ⊆ H, IsMatching Q ∧ (∑ u, ∑ v, w u v) ≤ (Q.card : ℝ) := by
  set val := ∑ u, ∑ v, w u v with hval
  have hslack : 0 ≤ (Fintype.card U : ℝ) - val := by
    have : val ≤ ∑ _u : U, (1:ℝ) := Finset.sum_le_sum fun u _ => h.left u
    simp at this
    linarith
  set D := ⌊(Fintype.card U : ℝ) - val⌋₊ with hD
  let nb (u : U) : Finset U := Finset.univ.filter fun v => w u v ≠ 0
  let t (u : U) : Finset (U ⊕ Fin D) := (nb u).disjSum Finset.univ
  have hall : ∀ S : Finset U, S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
    · simp
    have ht : S.biUnion t = (S.biUnion nb).disjSum Finset.univ := by
      ext x
      cases x with
      | inl v => simp [t]
      | inr d => simpa [t] using ⟨u0, hu0⟩
    rw [ht, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    have hin : ∑ u ∈ S, ∑ v, w u v ≤ ((S.biUnion nb).card : ℝ) := by
      have h1 : ∀ u ∈ S, ∑ v, w u v = ∑ v ∈ S.biUnion nb, w u v := by
        intro u hu
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv
        by_contra hne
        exact hv (Finset.mem_biUnion.mpr ⟨u, hu, by simpa [nb] using hne⟩)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      calc ∑ v ∈ S.biUnion nb, ∑ u ∈ S, w u v
          ≤ ∑ _v ∈ S.biUnion nb, (1:ℝ) := Finset.sum_le_sum fun v _ =>
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun u _ _ => h.nonneg u v).trans (h.right v)
        _ = _ := by simp
    have hout : ∑ u ∈ Sᶜ, ∑ v, w u v ≤ ((Sᶜ).card : ℝ) := by
      calc _ ≤ ∑ _u ∈ Sᶜ, (1:ℝ) := Finset.sum_le_sum fun u _ => h.left u
        _ = _ := by simp
    have hsum : val = ∑ u ∈ S, ∑ v, w u v + ∑ u ∈ Sᶜ, ∑ v, w u v :=
      (Finset.sum_add_sum_compl S _).symm
    have hcard : (S.card : ℝ) + (Sᶜ).card = Fintype.card U := by
      exact_mod_cast Finset.card_add_card_compl S
    have hfl := Nat.lt_floor_add_one ((Fintype.card U : ℝ) - val)
    rw [← hD] at hfl
    have hlt : (S.card : ℝ) < ((S.biUnion nb).card + D : ℕ) + 1 := by
      push_cast
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let Q : Finset (Edge U) := Finset.univ.filter fun e => f e.1 = Sum.inl e.2
  refine ⟨Q, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ he
    have he : f u = Sum.inl v := by simpa [Q] using he
    have hm := hmem u
    rw [he] at hm
    exact h.support u v (by simpa [t, nb] using hm)
  · rintro ⟨u, v⟩ he ⟨u', v'⟩ he' (rfl : u = u')
    have he : f u = Sum.inl v := by simpa [Q] using he
    have he' : f u = Sum.inl v' := by simpa [Q] using he'
    rw [Sum.inl_injective (he.symm.trans he')]
  · rintro ⟨u, v⟩ he ⟨u', v'⟩ he' (rfl : v = v')
    have he : f u = Sum.inl v := by simpa [Q] using he
    have he' : f u' = Sum.inl v := by simpa [Q] using he'
    rw [hf (he.trans he'.symm)]
  · have hcov : Finset.univ.image f ⊆ Q.image (fun e => Sum.inl e.2) ∪
        (Finset.univ : Finset (Fin D)).image Sum.inr := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      cases hfu : f u with
      | inl v =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u,v), by simpa [Q] using hfu, rfl⟩)
      | inr d => exact Finset.mem_union_right _ (by simp)
    have hc := Finset.card_le_card hcov
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ] at hc
    have hc2 : Fintype.card U ≤ Q.card + D :=
      hc.trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans (by simp))))
    have hfloor : (D:ℝ) ≤ (Fintype.card U : ℝ) - val := Nat.floor_le hslack
    have hc3 : (Fintype.card U : ℝ) ≤ Q.card + D := by exact_mod_cast hc2
    linarith

/-- The fractional matching is a function of the final memory state. The
pass number and the position within the pass are free. -/
structure FractionalMachine (U σ : Type) where
  start : σ
  step : ℕ → ℕ → σ → Option (Edge U) → σ
  output : σ → U → U → ℝ

namespace FractionalMachine
variable {U σ : Type} [Fintype U]

/-- Choose a matching in the support, whenever one of the right size exists. -/
def rounded (w : U → U → ℝ) : List (Edge U) :=
  if h : ∃ Q : Finset (Edge U), (∀ e ∈ Q, w e.1 e.2 ≠ 0) ∧ IsMatching Q ∧
      (∑ u, ∑ v, w u v) ≤ (Q.card : ℝ) then h.choose.toList else []

/-- The same program, reporting an ordinary matching at the end. -/
def toOnline (m : FractionalMachine U σ) : OnlineMachine U σ where
  start := m.start
  step p i s e := (m.step p i s e, [])
  output s := rounded (m.output s)

/-- The state after p passes. Outputs play no role in it. -/
def final (m : FractionalMachine U σ) (p : ℕ) (xs : List (Edge U)) : σ :=
  (m.toOnline.run p xs).memory

theorem written (m : FractionalMachine U σ) (p : ℕ) (xs : List (Edge U)) :
    (m.toOnline.run p xs).written = [] := by
  have step (s : OnlineMachine.History U σ) (e : Option (Edge U)) (h : s.written = []) :
      (m.toOnline.advance s e).written = [] := by
    simp [OnlineMachine.advance, toOnline, h]
  have pass (ys : List (Edge U)) (s : OnlineMachine.History U σ) (h : s.written = []) :
      (ys.foldl m.toOnline.read s).written = [] := by
    induction ys generalizing s with
    | nil => exact h
    | cons e ys ih => exact ih _ (step s (some e) h)
  have all (l : List (List (Edge U))) (s : OnlineMachine.History U σ) (h : s.written = []) :
      (l.foldl m.toOnline.scan s).written = [] := by
    induction l generalizing s with
    | nil => exact h
    | cons ys l ih => exact ih _ (step _ none (pass ys s h))
  exact all _ _ rfl

end FractionalMachine

/-- Total weight at least (1-ε) times the optimum, which is the side size. -/
def FractionalSuccess {U : Type} [Fintype U] (ε : ℝ) (xs : List (Edge U)) (w : U → U → ℝ) : Prop :=
  IsFractional xs.toFinset w ∧ (1-ε) * Fintype.card U ≤ ∑ u, ∑ v, w u v

theorem FractionalMachine.success {U σ : Type} [Fintype U] (m : FractionalMachine U σ)
    {p : ℕ} {ε : ℝ} {xs : List (Edge U)} (h : FractionalSuccess ε xs (m.output (m.final p xs))) :
    Success ε xs (m.toOnline.result p xs) := by
  set w := m.output (m.final p xs) with hw
  have hr : m.toOnline.result p xs = (rounded w).toFinset := by
    simp only [OnlineMachine.result, m.written p xs, List.nil_append]
    rfl
  have hex : ∃ Q : Finset (Edge U), (∀ e ∈ Q, w e.1 e.2 ≠ 0) ∧ IsMatching Q ∧
      (∑ u, ∑ v, w u v) ≤ (Q.card : ℝ) := by
    let H : Finset (Edge U) := Finset.univ.filter fun e => w e.1 e.2 ≠ 0
    have h' : IsFractional H w := ⟨h.1.nonneg, fun u v hne => by simpa [H] using hne,
      h.1.left, h.1.right⟩
    obtain ⟨Q, hQ, hm, hc⟩ := h'.round
    exact ⟨Q, fun e he => by simpa [H] using hQ he, hm, hc⟩
  rw [hr, rounded, dite_eq_left hex, Finset.toList_toFinset]
  obtain ⟨hs, hm, hc⟩ := hex.choose_spec
  exact ⟨fun e he => h.1.support e.1 e.2 (hs e he), hm, h.2.trans hc⟩

/-- An arbitrary random tape selects the program. The public maximal
matching is available throughout. -/
structure FractionalAlgorithm (U σ : Type) where
  Tape : Type
  [measurable : MeasurableSpace Tape]
  μ : Measure Tape
  [probability : IsProbabilityMeasure μ]
  scan : Finset (Edge U) → Tape → FractionalMachine U σ

attribute [instance] FractionalAlgorithm.measurable FractionalAlgorithm.probability

def FractionalAlgorithm.Works {U σ : Type} [Fintype U] (a : FractionalAlgorithm U σ)
    (p : ℕ) (ε ρ : ℝ) : Prop :=
  ∀ pub xs, Legal pub xs →
    let E := {r : a.Tape |
      FractionalSuccess ε xs ((a.scan pub r).output ((a.scan pub r).final p xs))}
    MeasurableSet E ∧ ρ ≤ a.μ.real E

def FractionalPossible (p n bits : ℕ) (ε ρ : ℝ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ), Fintype.card σ ≤ 2 ^ bits ∧
    ∃ a : FractionalAlgorithm (Fin n) σ, a.Works p ε ρ

/-- Rounding the output costs neither memory nor passes. The tape is first
replaced by a finite mixture, so the larger success event of the rounded
program is measurable. -/
theorem fractional_to_tape {p n bits : ℕ} {ε ρ : ℝ} :
    FractionalPossible p n bits ε ρ → TapePossible p n bits ε ρ := by
  rintro ⟨σ, fσ, hbits, a, ha⟩
  let : Finite (LegalInput (Fin n)) := finite_inputs _
  let P (r : a.Tape) (i : LegalInput (Fin n)) :=
    FractionalSuccess ε i.val.2
      ((a.scan i.val.1 r).output ((a.scan i.val.1 r).final p i.val.2))
  obtain ⟨C, fC, mass, rep, hnn, ht, hP⟩ :=
    finite_events a.μ P (fun i => (ha _ _ i.property).1)
  let : MeasurableSpace C := ⊤
  let ν : Measure C := ∑ i, ENNReal.ofReal (mass i) • Measure.dirac i
  have hν (E : Set C) : ν E = ENNReal.ofReal (∑ i, mass i * (if i ∈ E then (1:ℝ) else 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (hnn i) (by split <;> norm_num))]
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.dirac_apply' i (MeasurableSpace.measurableSet_top)]
    by_cases hi : i ∈ E <;> simp [hi]
  have prob : IsProbabilityMeasure ν := ⟨by rw [hν]; simp [ht]⟩
  let b : TapeAlgorithm (Fin n) σ :=
    { Tape := C, μ := ν, scan := fun pub i => (a.scan pub (rep i)).toOnline }
  refine ⟨σ, fσ, hbits, b, ?_⟩
  intro pub xs hx
  refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
  have h1 := (ha pub xs hx).2.trans_eq (hP ⟨(pub,xs),hx⟩)
  refine h1.trans ?_
  change _ ≤ (ν _).toReal
  rw [hν, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun i _ => mul_nonneg (hnn i) (by split <;> norm_num))]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hnn i)
  by_cases hi : P (rep i) ⟨(pub,xs),hx⟩
  · have hgood : i ∈ {r : C | Success ε xs ((b.scan pub r).result p xs)} :=
      FractionalMachine.success _ hi
    rw [ite_eq_left hi, ite_eq_left hgood]
  · rw [ite_eq_right hi]
    split <;> norm_num

/-- The space lower bound for outputting a fractional matching. -/
theorem fractional_space_lower_bound {p : ℕ} {ε ρ : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (hρ : 0 < ρ) (hgap : ε < 1 / (4 * (p:ℝ)^2 - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, FractionalPossible p (N/2) s ε ρ →
        (N:ℝ) * Real.exp (c * rate p N) ≤ s := by
  obtain ⟨c, hc, bound⟩ := space_lower_bound hp hε hρ hgap
  refine ⟨c, hc, ?_⟩
  filter_upwards [bound] with N hN
  exact fun s h => hN s (fractional_to_tape h)

/-- The pass lower bound for outputting a fractional matching. -/
theorem fractional_pass_lower_bound {ε ρ : ℝ} (hε : 0 < ε) (hsmall : ε < 1/3) (hρ : 0 < ρ)
    (K : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p s : ℕ, (s:ℝ) ≤ K * N * (Real.log N)^a →
      FractionalPossible p (N/2) s ε ρ → ⌈Real.sqrt (1/ε+1) / 2⌉₊ ≤ p := by
  filter_upwards [pass_lower_bound hε hsmall hρ K a] with N hN
  exact fun p s hs h => hN p s hs (fractional_to_tape h)

end
end Matching
