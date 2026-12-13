import Matching.Online
import Mathlib.MeasureTheory.Measure.Real

/-!
# Arbitrary random tapes

No finiteness or independence assumption is imposed on the random tape.
A tape determines a clocked program, and only its success event on each
legal input needs to be measurable. Since legal inputs are finite in
number, the vector of all those events gives a finite measurable
partition. One representative per class preserves the success probability
of every legal input simultaneously.
-/

namespace Matching
open MeasureTheory
open scoped Classical
noncomputable section

/-- A sample from an arbitrary probability space chooses a full program.
Both the public matching and the random tape are available throughout. -/
structure TapeAlgorithm (U σ : Type) where
  Tape : Type
  [measurable : MeasurableSpace Tape]
  μ : Measure Tape
  [probability : IsProbabilityMeasure μ]
  scan : Finset (Edge U) → Tape → OnlineMachine U σ

attribute [instance] TapeAlgorithm.measurable TapeAlgorithm.probability

def TapeAlgorithm.Works {U σ : Type} [Fintype U] (a : TapeAlgorithm U σ)
    (p : ℕ) (ε ρ : ℝ) : Prop :=
  ∀ pub xs, Legal pub xs →
    let E := {r : a.Tape | Success ε xs ((a.scan pub r).result p xs)}
    MeasurableSet E ∧ ρ ≤ a.μ.real E

/-- Possibility with arbitrary tapes, a free clock, and write-only reports. -/
def TapePossible (p n bits : ℕ) (ε ρ : ℝ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ), Fintype.card σ ≤ 2 ^ bits ∧
    ∃ a : TapeAlgorithm (Fin n) σ, a.Works p ε ρ

abbrev LegalInput (U : Type) [Fintype U] :=
  {i : Finset (Edge U) × List (Edge U) // Legal i.1 i.2}

/-- A legal list contains no repetitions, so its first \(|U|^2\) entries
with blanks for missing positions determine it. -/
theorem finite_inputs (U : Type) [Fintype U] : Finite (LegalInput U) := by
  let f (i : LegalInput U) :=
    (i.val.1, fun j : Fin (Fintype.card (Edge U)) => i.val.2[j.val]?)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    exact hx
  apply List.ext_getElem?
  intro j
  by_cases hj : j < Fintype.card (Edge U)
  · exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
  · have hlen (i : LegalInput U) : i.val.2.length ≤ j :=
      i.property.distinct.length_le_card.trans (le_of_not_gt hj)
    rw [List.getElem?_eq_none (hlen x),List.getElem?_eq_none (hlen y)]

/-- Simultaneously match all probabilities of a finite family of measurable
predicates by a finite distribution on samples of the original space. -/
theorem finite_events {Γ X : Type} [MeasurableSpace Γ] [Finite X]
    (μ : Measure Γ) [IsProbabilityMeasure μ] (P : Γ → X → Prop)
    (hm : ∀ x, MeasurableSet {r | P r x}) :
    ∃ (C : Type) (_ : Fintype C) (mass : C → ℝ) (rep : C → Γ),
      (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i = 1) ∧
      ∀ x, μ.real {r | P r x} =
        ∑ i, mass i * (if P (rep i) x then (1:ℝ) else 0) := by
  let C : Type := Set.range P
  let : Fintype C := Fintype.ofFinite C
  let cls (r : Γ) : C := ⟨P r,r,rfl⟩
  let cell (i : C) := {r | cls r = i}
  let rep (i : C) : Γ := Classical.choose i.property
  have hrep (i : C) : P (rep i) = i.val := Classical.choose_spec i.property
  have mcell (i : C) : MeasurableSet (cell i) := by
    have he : cell i = ⋂ x : X, {r | P r x ↔ i.val x} := by
      ext r
      simp only [cell, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h x => Iff.of_eq (congrFun (congrArg Subtype.val h) x),
        fun h => Subtype.ext (funext fun x => propext (h x))⟩
    rw [he]
    apply MeasurableSet.iInter
    intro x
    by_cases hx : i.val x
    · simpa [hx] using hm x
    · simp only [hx, iff_false]
      exact (hm x).compl
  let mass (i : C) := μ.real (cell i)
  have project (Q : C → Prop) :
      μ.real {r | Q (cls r)} = ∑ i, mass i * (if Q i then (1:ℝ) else 0) := by
    let E (i : C) := {r | cls r = i ∧ Q i}
    have hE : {r | Q (cls r)} = ⋃ i, E i := by
      ext r
      simp [E]
    have mE (i : C) : MeasurableSet (E i) := by
      by_cases h : Q i
      · simpa [E,h,cell] using mcell i
      · simp [E,h]
    have disj : Pairwise (Function.onFun Disjoint E) := by
      intro i j h
      exact Set.disjoint_left.mpr fun _ hi hj => h (hi.1.symm.trans hj.1)
    rw [hE, measureReal_iUnion_fintype disj mE]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Q i <;> simp [E,hi,cell,mass]
  refine ⟨C,inferInstance,mass,rep,fun _ => measureReal_nonneg,?_,?_⟩
  · simpa using (project fun _ => True).symm
  · intro x
    have h := project fun i => P (rep i) x
    simp only [hrep] at h ⊢
    exact h

/-- Replacing arbitrary random tapes by a finite mixture costs no memory
and does not change the pass budget or success threshold. -/
theorem tape_to_online {p n bits : ℕ} {ε ρ : ℝ} :
    TapePossible p n bits ε ρ → OnlinePossible p n bits ε ρ := by
  rintro ⟨σ,fσ,hbits,a,ha⟩
  let : Finite (LegalInput (Fin n)) := finite_inputs _
  let P (r : a.Tape) (i : LegalInput (Fin n)) :=
    Success ε i.val.2 ((a.scan i.val.1 r).result p i.val.2)
  obtain ⟨C,fC,mass,rep,hnn,ht,hP⟩ :=
    finite_events a.μ P (fun i => (ha _ _ i.property).1)
  let b : OnlineAlgorithm (Fin n) σ :=
    { Coin := C, finite := fC, mass := mass, nonneg := hnn, total := ht,
      scan := fun pub i => a.scan pub (rep i) }
  refine ⟨σ,fσ,hbits,b,?_⟩
  intro pub xs hx
  exact (ha pub xs hx).2.trans_eq (hP ⟨(pub,xs),hx⟩)

end
end Matching
