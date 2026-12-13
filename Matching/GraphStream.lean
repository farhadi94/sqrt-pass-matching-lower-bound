import Matching.Model
import Matching.Schedule
import Matching.GraphClosed
import Matching.GraphPad

/-!
# Adversarial stream order

Enumerate the edge blocks in decreasing order of table depth. The last
block belongs to the player supplying the initial row. It also contains
the public matching and all padding edges. Equal inputs to one player
give identical lists for that player's segment, including their order.
-/

namespace Matching.Graph.Network
noncomputable section
open scoped Classical

variable {I A Z T P V B L : Type} [Fintype P] [Fintype V] [Fintype B] [Fintype L]
variable (g : Network I A Z T P V B) (φ : Side P V B ↪ L)

def segment (x : I × T) : ℕ → List (Edge L)
  | 0 => (Pad.add φ (g.block x.1 x.2 0)).toList
  | k+1 => ((g.block x.1 x.2 (k+1)).image (Pad.pair φ)).toList

def stream (p : ℕ) (x : I × T) : List (Edge L) :=
  (Schedule.round p).flatMap (g.segment φ x)

theorem segment_first (x y : I × T) (e : x.1 = y.1) :
    g.segment φ x 0 = g.segment φ y 0 := by
  have h : g.block x.1 x.2 0 = g.block y.1 y.2 0 := by
    ext z
    simp only [mem_block,edgeAt,e]
  rw [segment,segment,h]

theorem segment_next (x y : I × T) (k : ℕ) (e : g.wire x.2 k = g.wire y.2 k) :
    g.segment φ x (k+1) = g.segment φ y (k+1) := by
  have h : g.block x.1 x.2 (k+1) = g.block y.1 y.2 (k+1) := by
    ext z
    simp only [mem_block,edgeAt,e]
  rw [segment,segment,h]

theorem mem_segment {x : I × T} {k : ℕ} {e : Edge L} :
    e ∈ g.segment φ x k ↔
      (∃ u v, (u,v) ∈ g.block x.1 x.2 k ∧ e = (φ u,φ v)) ∨
      (k = 0 ∧ e.1 = e.2 ∧ e.1 ∉ Set.range φ) := by
  cases k with
  | zero => simp only [segment,Finset.mem_toList,Pad.mem_add,true_and]
  | succ k =>
    rw [segment,Finset.mem_toList,Finset.mem_image]
    constructor
    · rintro ⟨⟨u,v⟩,hu,rfl⟩
      exact Or.inl ⟨u,v,hu,rfl⟩
    · rintro (⟨u,v,hu,rfl⟩|⟨h,_⟩)
      · exact ⟨(u,v),hu,rfl⟩
      · cases h

variable {g} {p : ℕ}

theorem Valid.segment_unique (h : g.Valid p) {x : I × T} {k l : ℕ} {e : Edge L}
    (hk : e ∈ g.segment φ x k) (hl : e ∈ g.segment φ x l) : k = l := by
  rcases (g.mem_segment φ).mp hk with ⟨u,v,hu,rfl⟩ | ⟨hk,_,hn⟩ <;>
    rcases (g.mem_segment φ).mp hl with ⟨a,b,ha,he⟩ | ⟨hl,_,hm⟩
  · have he' : (u,v) = (a,b) := Pad.pair_inj φ he
    rw [← he'] at ha
    exact h.block_unique hu ha
  · exact (hm ⟨u,rfl⟩).elim
  · exact (hn ⟨a,(congrArg Prod.fst he).symm⟩).elim
  · exact hk.trans hl.symm

theorem Valid.stream_nodup (h : g.Valid p) (x : I × T) :
    (g.stream φ p x).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · rintro (_|k) _ <;> rw [segment] <;> exact Finset.nodup_toList _
  · have nd : (Schedule.round p).Nodup := List.nodup_reverse.mpr List.nodup_range
    apply (List.nodup_iff_pairwise_ne.mp nd).imp
    intro k l hne
    exact List.disjoint_left.mpr fun _ hk hl => hne (h.segment_unique φ hk hl)

theorem Valid.stream_edges (h : g.Valid p) (x : I × T) :
    (g.stream φ p x).toFinset = Pad.add φ (g.graph x.1 x.2) := by
  ext e
  rw [List.mem_toFinset,stream,List.mem_flatMap,Pad.mem_add]
  simp only [Schedule.round,List.mem_reverse,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨k,_,he⟩
    rcases (g.mem_segment φ).mp he with ⟨u,v,hu,hv⟩ | ⟨_,hd⟩
    · exact Or.inl ⟨u,v,g.mem_block_graph hu,hv⟩
    · exact Or.inr hd
  · rintro (⟨u,v,hu,hv⟩ | hd)
    · obtain ⟨k,hk,he⟩ := h.exists_block hu
      exact ⟨k,hk,(g.mem_segment φ).mpr (Or.inl ⟨u,v,he,hv⟩)⟩
    · exact ⟨0,Nat.zero_le _,(g.mem_segment φ).mpr (Or.inr ⟨rfl,hd⟩)⟩

theorem Valid.legal (h : g.Valid p) (x : I × T) :
    Legal (Pad.add φ (pub P V B)) (g.stream φ p x) := by
  refine ⟨h.stream_nodup φ x,?_,?_,Pad.add_matching φ pub_isMatching,?_⟩ <;>
    rw [h.stream_edges φ x]
  · exact Pad.add_perfect φ (h.perfect x.1 x.2)
  · exact Pad.add_subset φ (g.pub_subset x.1 x.2)
  · exact Pad.add_maximal φ (g.pub_maximal x.1 x.2)

end
end Matching.Graph.Network
