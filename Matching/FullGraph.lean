import Matching.General

/-!
# A consistency check on the streaming model

A one-pass program can store every edge in an N-by-N bit array, then
output an exact maximum matching. This tests the legal inputs, the output
semantics and the probability requirement used by the lower bound.
-/

namespace Matching
open MeasureTheory
open scoped Classical
noncomputable section
namespace FullGraph
variable {N : ℕ}

abbrev Memory (N : ℕ) := Finset (Edge (Fin N))

private def choices (E : Memory N) := E.powerset.filter GeneralMatching

private theorem exists_best (E : Memory N) :
    ∃ Q ∈ choices E, (choices E).sup Finset.card = Q.card := by
  apply Finset.exists_mem_eq_sup
  refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
  simp [GeneralMatching, Graph.IsMatching]

private def best (E : Memory N) := (exists_best E).choose

private def machine (N : ℕ) : OnlineMachine (Fin N) (Memory N) where
  start := ∅
  step _ _ E e := (e.elim E (fun a => insert a E), [])
  output E := (best E).toList

open OnlineMachine

private theorem reads (xs : List (Edge (Fin N))) (h : History (Fin N) (Memory N)) :
    (xs.foldl (machine N).read h).memory = h.memory ∪ xs.toFinset ∧
    (xs.foldl (machine N).read h).written = h.written := by
  induction xs generalizing h with
  | nil => simp
  | cons e xs ih =>
    rw [List.foldl_cons]
    obtain ⟨h₁,h₂⟩ := ih ((machine N).read h e)
    rw [h₁,h₂]
    simp only [OnlineMachine.read,advance,machine,Option.elim_some,List.append_nil,List.toFinset_cons,
      and_true]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

private theorem result (xs : List (Edge (Fin N))) :
    (machine N).result 1 xs = best xs.toFinset := by
  obtain ⟨h₁,h₂⟩ := reads xs (machine N).startHistory
  simp only [OnlineMachine.result,run,List.replicate_succ,List.replicate_zero,List.foldl_cons,
    List.foldl_nil,scan,advance,h₁,h₂]
  simp [startHistory,machine]

private theorem works (xs : List (Edge (Fin N))) :
    GeneralSuccess 0 xs ((machine N).result 1 xs) := by
  rw [result]
  obtain ⟨hm,heq⟩ := (exists_best xs.toFinset).choose_spec
  obtain ⟨hsub,hmatch⟩ := Finset.mem_filter.mp hm
  refine ⟨Finset.mem_powerset.mp hsub,hmatch,?_⟩
  have he : generalOpt xs = (best xs.toFinset).card := heq
  simp [he]

/-- A deterministic program is a distribution supported on one program. -/
def algorithm (N : ℕ) : GeneralAlgorithm N (Memory N) where
  Tape := Unit
  μ := Measure.dirac ()
  probability := ⟨Measure.dirac_apply_of_mem (Set.mem_univ ())⟩
  scan _ _ := machine N

theorem exact_one_pass (N : ℕ) : GeneralPossible 1 N (N*N) 0 1 := by
  refine ⟨Memory N, inferInstance, ?_, algorithm N, ?_⟩
  · simp [Memory,Edge,Fintype.card_finset]
  intro xs _
  have h : {r : (algorithm N).Tape |
      GeneralSuccess 0 xs (((algorithm N).scan (generalOpt xs) r).result 1 xs)} = Set.univ := by
    exact Set.eq_univ_of_forall fun _ => works xs
  dsimp only
  rw [h,probReal_univ]
  exact ⟨MeasurableSet.univ,le_rfl⟩

end FullGraph
end
end Matching
