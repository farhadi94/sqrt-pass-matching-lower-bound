import Matching.Tape

/-!
# Maximum matching on general simple graphs

There are N vertices in total. Each undirected edge is listed once with
its smaller endpoint first. An algorithm may use the optimum cardinality,
an arbitrary random tape, a free clock and write-only output.

Use labels below N/2 for the left side of a bipartite instance, then the
next N/2 labels for the right side. The possible last vertex is isolated.
The reduction preserves the pass budget and the working state exactly.
-/

namespace Matching
open MeasureTheory Graph
open scoped Classical
noncomputable section

variable {N p bits : ℕ} {σ : Type} {ε ρ : ℝ}

structure GeneralLegal (xs : List (Edge (Fin N))) : Prop where
  distinct : xs.Nodup
  forward : ∀ e ∈ xs, e.1 < e.2

/-- Both endpoint projections are injective, and their images are disjoint.
This forbids a repeated vertex even if it changes endpoint positions. -/
def GeneralMatching (Q : Finset (Edge (Fin N))) : Prop :=
  IsMatching Q ∧ ∀ e ∈ Q, ∀ f ∈ Q, e.1 ≠ f.2

/-- The maximum cardinality of any matching in the input graph. -/
def generalOpt (xs : List (Edge (Fin N))) : ℕ :=
  (xs.toFinset.powerset.filter GeneralMatching).sup Finset.card

def GeneralSuccess (ε : ℝ) (xs : List (Edge (Fin N))) (Q : Finset (Edge (Fin N))) : Prop :=
  Q ⊆ xs.toFinset ∧ GeneralMatching Q ∧ (1-ε) * generalOpt xs ≤ (Q.card : ℝ)

/-- The first argument of scan is the known optimum cardinality. -/
structure GeneralAlgorithm (N : ℕ) (σ : Type) where
  Tape : Type
  [measurable : MeasurableSpace Tape]
  μ : Measure Tape
  [probability : IsProbabilityMeasure μ]
  scan : ℕ → Tape → OnlineMachine (Fin N) σ

attribute [instance] GeneralAlgorithm.measurable GeneralAlgorithm.probability

def GeneralAlgorithm.Works (a : GeneralAlgorithm N σ) (p : ℕ) (ε ρ : ℝ) : Prop :=
  ∀ xs, GeneralLegal xs →
    let E := {r : a.Tape | GeneralSuccess ε xs ((a.scan (generalOpt xs) r).result p xs)}
    MeasurableSet E ∧ ρ ≤ a.μ.real E

def GeneralPossible (p N bits : ℕ) (ε ρ : ℝ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ), Fintype.card σ ≤ 2 ^ bits ∧
    ∃ a : GeneralAlgorithm N σ, a.Works p ε ρ

namespace General
variable (N)

abbrev Half (N : ℕ) := Fin (N/2)

def left (u : Half N) : Fin N := ⟨u.val, by omega⟩
def right (v : Half N) : Fin N := ⟨N/2 + v.val, by omega⟩

theorem left_inj : Function.Injective (left N) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val N) h)

theorem right_inj : Function.Injective (right N) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem forward (u v : Half N) : left N u < right N v := by
  change u.val < N/2 + v.val
  omega

def encode (e : Edge (Half N)) : Edge (Fin N) := (left N e.1,right N e.2)

theorem encode_inj : Function.Injective (encode N) :=
  fun _ _ h => Prod.ext (left_inj N (congrArg Prod.fst h)) (right_inj N (congrArg Prod.snd h))

variable {N}

theorem legal {pub : Finset (Edge (Half N))} {xs : List (Edge (Half N))}
    (h : Legal pub xs) : GeneralLegal (xs.map (encode N)) := by
  refine ⟨h.distinct.map (encode_inj N),?_⟩
  intro e he
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
  exact forward N f.1 f.2

theorem image_matching {Q : Finset (Edge (Half N))} (h : IsMatching Q) :
    GeneralMatching (Q.image (encode N)) := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro e he f hf <;>
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he <;>
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hf
  · intro heq
    exact congrArg (encode N) (h.1 hu hv (left_inj N heq))
  · intro heq
    exact congrArg (encode N) (h.2 hu hv (right_inj N heq))
  · exact (forward N u.1 v.2).ne

def pull (Q : Finset (Edge (Fin N))) : Finset (Edge (Half N)) :=
  Finset.univ.filter (fun e => encode N e ∈ Q)

theorem mem_pull {Q : Finset (Edge (Fin N))} {e : Edge (Half N)} :
    e ∈ pull Q ↔ encode N e ∈ Q := by
  simp [pull]

theorem pull_matching {Q : Finset (Edge (Fin N))} (h : GeneralMatching Q) :
    IsMatching (pull Q) := by
  constructor <;> intro e he f hf h'
  · exact encode_inj N (h.1.1 (mem_pull.mp he) (mem_pull.mp hf) (congrArg (left N) h'))
  · exact encode_inj N (h.1.2 (mem_pull.mp he) (mem_pull.mp hf) (congrArg (right N) h'))

theorem pull_card {Q : Finset (Edge (Fin N))} {xs : List (Edge (Half N))}
    (h : Q ⊆ (xs.map (encode N)).toFinset) : (pull Q).card = Q.card := by
  have he : (pull Q).image (encode N) = Q := by
    ext e
    constructor
    · intro h'
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h'
      exact mem_pull.mp hf
    · intro h'
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (h h'))
      exact Finset.mem_image.mpr ⟨f,mem_pull.mpr h',rfl⟩
  rw [← Finset.card_image_of_injective _ (encode_inj N),he]

theorem opt {pub : Finset (Edge (Half N))} {xs : List (Edge (Half N))}
    (h : Legal pub xs) : generalOpt (xs.map (encode N)) = N/2 := by
  unfold generalOpt
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro Q hQ
    obtain ⟨hs,hm⟩ := Finset.mem_filter.mp hQ
    rw [← pull_card (Finset.mem_powerset.mp hs),
      ← Finset.card_image_of_injOn (pull_matching hm).1]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  · obtain ⟨Q,hQ,hm,hq⟩ := h.perfect
    have hs : Q.image (encode N) ⊆ (xs.map (encode N)).toFinset := by
      intro e he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      have hx : u ∈ xs := by simpa only [List.mem_toFinset] using hQ hu
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hx,rfl⟩)
    have he : (Q.image (encode N)).card = N/2 := by
      rw [Finset.card_image_of_injective _ (encode_inj N),hq,Fintype.card_fin]
    exact he.ge.trans (Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hs,image_matching hm⟩))

theorem pull_success {pub : Finset (Edge (Half N))} {xs : List (Edge (Half N))}
    (h : Legal pub xs) {Q : Finset (Edge (Fin N))}
    (hs : GeneralSuccess ε (xs.map (encode N)) Q) : Success ε xs (pull Q) := by
  refine ⟨?_,pull_matching hs.2.1,?_⟩
  · intro e he
    obtain ⟨f,hf,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp (hs.1 (mem_pull.mp he)))
    rw [← encode_inj N heq]
    simpa only [List.mem_toFinset] using hf
  · rw [pull_card hs.1,Fintype.card_fin,← opt h]
    exact hs.2.2

/-- Each output edge can be decoded independently as it is written.
Reports outside the encoded bipartite graph may be discarded. -/
def decode (e : Edge (Fin N)) : Option (Edge (Half N)) :=
  if h : ∃ f, encode N f = e then some h.choose else none

theorem decode_iff {e : Edge (Fin N)} {f : Edge (Half N)} :
    decode e = some f ↔ encode N f = e := by
  unfold decode
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun he => encode_inj N (h.choose_spec.trans he.symm)⟩
  next h => exact iff_of_false (by simp) (fun he => h ⟨f,he⟩)

def machine (m : OnlineMachine (Fin N) σ) : OnlineMachine (Half N) σ where
  start := m.start
  step t j s e :=
    let out := m.step t j s (e.map (encode N))
    (out.1,out.2.filterMap decode)
  output s := (m.output s).filterMap decode

section simulator

open OnlineMachine

private def project (s : History (Fin N) σ) : History (Half N) σ :=
  ⟨s.memory,s.pass,s.pos,s.written.filterMap decode⟩

variable (m : OnlineMachine (Fin N) σ)

private theorem advance_eq (s : History (Fin N) σ) (e : Option (Edge (Half N))) :
    (machine m).advance (project s) e = project (m.advance s (e.map (encode N))) := by
  cases e <;> simp only [advance,machine,project,Option.map_none,Option.map_some,
    Option.isSome_some,Option.isSome_none,List.filterMap_append]

private theorem scan_eq (s : History (Fin N) σ) (xs : List (Edge (Half N))) :
    (machine m).scan (project s) xs = project (m.scan s (xs.map (encode N))) := by
  induction xs generalizing s with
  | nil => exact advance_eq m s none
  | cons e xs ih =>
    change (machine m).scan ((machine m).advance (project s) (some e)) xs =
      project (m.scan (m.advance s (some (encode N e))) (xs.map (encode N)))
    rw [advance_eq]
    exact ih _

private theorem passes (t : ℕ) (s : History (Fin N) σ) (xs : List (Edge (Half N))) :
    (List.replicate t xs).foldl (machine m).scan (project s) =
      project ((List.replicate t (xs.map (encode N))).foldl m.scan s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [List.replicate_succ,List.foldl_cons,scan_eq,ih]

theorem result (p : ℕ) (xs : List (Edge (Half N))) :
    (machine m).result p xs = pull (m.result p (xs.map (encode N))) := by
  have hr : (machine m).run p xs = project (m.run p (xs.map (encode N))) :=
    passes m p m.startHistory xs
  ext e
  rw [mem_pull]
  simp only [OnlineMachine.result,hr]
  simp [machine,project,decode_iff]

end simulator

private abbrev Input (N : ℕ) := {xs : List (Edge (Fin N)) // GeneralLegal xs}

private theorem finite_inputs (N : ℕ) : Finite (Input N) := by
  let f (xs : Input N) := fun j : Fin (Fintype.card (Edge (Fin N))) => xs.val[j.val]?
  apply Finite.of_injective f
  intro xs ys h
  apply Subtype.ext
  apply List.ext_getElem?
  intro j
  by_cases hj : j < Fintype.card (Edge (Fin N))
  · exact congrFun h ⟨j,hj⟩
  · have hlen (i : Input N) : i.val.length ≤ j :=
      i.property.distinct.length_le_card.trans (le_of_not_gt hj)
    rw [List.getElem?_eq_none (hlen xs),List.getElem?_eq_none (hlen ys)]

/-- Decoding may turn an unsuccessful run into a successful one. To ensure
measurability after decoding, pick a representative tape for each vector
of original success events before changing the program. -/
private theorem representatives {Γ X : Type} [MeasurableSpace Γ] [Finite X]
    (P : Γ → X → Prop) (hm : ∀ x, MeasurableSet {r | P r x}) :
    ∃ rep : Γ → Γ, (∀ r, P (rep r) = P r) ∧
      ∀ Q : Γ → Prop, MeasurableSet {r | Q (rep r)} := by
  let C := Set.range P
  let cls (r : Γ) : C := ⟨P r,r,rfl⟩
  let pick (i : C) := Classical.choose i.property
  refine ⟨fun r => pick (cls r),fun r => Classical.choose_spec (cls r).property,?_⟩
  intro Q
  have hcell (i : C) : MeasurableSet {r | cls r = i} := by
    have he : {r | cls r = i} = ⋂ x : X, {r | P r x ↔ i.val x} := by
      ext r
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact ⟨fun h x => Iff.of_eq (congrFun (congrArg Subtype.val h) x),
        fun h => Subtype.ext (funext fun x => propext (h x))⟩
    rw [he]
    apply MeasurableSet.iInter
    intro x
    by_cases hx : i.val x
    · simpa [hx] using hm x
    · simp only [hx,iff_false]
      exact (hm x).compl
  have he : {r | Q (pick (cls r))} = ⋃ i : C, {r | cls r = i ∧ Q (pick i)} := by
    ext r
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    exact ⟨fun h => ⟨cls r,rfl,h⟩,fun ⟨_,h,hq⟩ => h.symm ▸ hq⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : Q (pick i)
  · simpa [hi] using hcell i
  · simp [hi]

end General

/-- A general-graph algorithm yields one on promised bipartite graphs
with the same space, number of passes and success threshold. -/
theorem general_to_tape :
    GeneralPossible p N bits ε ρ → TapePossible p (N/2) bits ε ρ := by
  rintro ⟨σ,fσ,hbits,a,ha⟩
  let : Finite (General.Input N) := General.finite_inputs N
  let P (r : a.Tape) (xs : General.Input N) :=
    GeneralSuccess ε xs.val ((a.scan (generalOpt xs.val) r).result p xs.val)
  obtain ⟨rep,he,hm⟩ := General.representatives P (fun xs => (ha _ xs.property).1)
  let b : TapeAlgorithm (Fin (N/2)) σ :=
    { Tape := a.Tape, μ := a.μ,
      scan := fun _ r => General.machine (a.scan (N/2) (rep r)) }
  refine ⟨σ,fσ,hbits,b,?_⟩
  intro pub xs h
  let Q (r : a.Tape) := Success ε xs ((General.machine (a.scan (N/2) r)).result p xs)
  refine ⟨hm Q, (ha _ (General.legal h)).2.trans (measureReal_mono ?_)⟩
  intro r hr
  let input : General.Input N := ⟨xs.map (General.encode N),General.legal h⟩
  have good : P (rep r) input := by rw [he r]; exact hr
  change GeneralSuccess ε (xs.map (General.encode N))
    ((a.scan (generalOpt (xs.map (General.encode N))) (rep r)).result p
      (xs.map (General.encode N))) at good
  rw [General.opt h] at good
  change Q (rep r)
  unfold Q
  rw [General.result]
  exact General.pull_success h good

end
end Matching
