import Matching.Graph

/-!
# Padding a bipartite graph

Relabel both sides by one embedding and match each extra pair of vertices
to each other. Pulling a matching back loses at most the number of extra
vertices on one side.
-/

namespace Matching.Graph.Pad
noncomputable section
open scoped Classical

variable {U L : Type} (φ : U ↪ L)

def pair (e : U × U) : L × L := (φ e.1, φ e.2)

theorem pair_inj : Function.Injective (pair φ) :=
  fun _ _ h => Prod.ext (φ.injective (congrArg Prod.fst h))
    (φ.injective (congrArg Prod.snd h))

section image
variable [Fintype U] [Fintype L]

def add (G : Finset (U × U)) : Finset (L × L) :=
  G.image (pair φ) ∪
    (Finset.univ.filter (fun x => x ∉ Set.range φ)).image (fun x => (x,x))

variable {G Q : Finset (U × U)} {e : L × L}

theorem mem_add : e ∈ add φ G ↔
    (∃ u v, (u,v) ∈ G ∧ e = (φ u,φ v)) ∨
    (e.1 = e.2 ∧ e.1 ∉ Set.range φ) := by
  rw [add,Finset.mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨⟨u,v⟩,hg,rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨u,v,hg,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨rfl,(Finset.mem_filter.mp hx).2⟩
  · rintro (⟨u,v,hu,rfl⟩ | ⟨he,h⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨(u,v),hu,rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr
        ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩, Prod.ext rfl he⟩)

theorem mem_pair {e : U × U} : pair φ e ∈ add φ G ↔ e ∈ G := by
  constructor
  · intro he
    rcases (mem_add φ).mp he with ⟨u,v,h,heq⟩ | ⟨_,hn⟩
    · have h' : e = (u,v) := pair_inj φ heq
      rwa [h']
    · exact (hn ⟨e.1,rfl⟩).elim
  · intro he
    exact (mem_add φ).mpr (Or.inl ⟨e.1,e.2,he,rfl⟩)

theorem add_subset (h : Q ⊆ G) : add φ Q ⊆ add φ G := by
  intro e he
  apply (mem_add φ).mpr
  rcases (mem_add φ).mp he with ⟨u,v,hu,hv⟩ | h'
  · exact Or.inl ⟨u,v,h hu,hv⟩
  · exact Or.inr h'

theorem add_matching (hm : IsMatching Q) : IsMatching (add φ Q) := by
  constructor
  · intro e he f hf h
    rcases (mem_add φ).mp he with ⟨u,v,hu,rfl⟩ | ⟨de,ne⟩ <;>
      rcases (mem_add φ).mp hf with ⟨w,z,hw,rfl⟩ | ⟨df,nf⟩
    · exact congrArg (pair φ) (hm.1 hu hw (φ.injective h))
    · exact (nf ⟨u,h⟩).elim
    · exact (ne ⟨w,h.symm⟩).elim
    · exact Prod.ext h (de.symm.trans (h.trans df))
  · intro e he f hf h
    rcases (mem_add φ).mp he with ⟨u,v,hu,rfl⟩ | ⟨de,ne⟩ <;>
      rcases (mem_add φ).mp hf with ⟨w,z,hw,rfl⟩ | ⟨df,nf⟩
    · exact congrArg (pair φ) (hm.2 hu hw (φ.injective h))
    · exact (nf ⟨v,h.trans df.symm⟩).elim
    · exact (ne ⟨z,h.symm.trans de.symm⟩).elim
    · exact Prod.ext (de.trans (h.trans df.symm)) h

theorem add_maximal [DecidableEq U] [DecidableEq L]
    (h : ∀ e ∈ G, e.1 ∈ Q.image Prod.fst ∨ e.2 ∈ Q.image Prod.snd) :
    ∀ e ∈ add φ G, e.1 ∈ (add φ Q).image Prod.fst ∨ e.2 ∈ (add φ Q).image Prod.snd := by
  intro e he
  rcases (mem_add φ).mp he with ⟨u,v,hg,rfl⟩ | hd
  · rcases h _ hg with h' | h'
    · obtain ⟨e,he,hx⟩ := Finset.mem_image.mp h'
      exact Or.inl (Finset.mem_image.mpr
        ⟨pair φ e,(mem_pair φ).mpr he,congrArg φ hx⟩)
    · obtain ⟨e,he,hx⟩ := Finset.mem_image.mp h'
      exact Or.inr (Finset.mem_image.mpr
        ⟨pair φ e,(mem_pair φ).mpr he,congrArg φ hx⟩)
  · exact Or.inl (Finset.mem_image.mpr ⟨e,(mem_add φ).mpr (Or.inr hd),rfl⟩)

theorem add_card (G : Finset (U × U)) :
    (add φ G).card = G.card + (Fintype.card L - Fintype.card U) := by
  have hdiag : Function.Injective (fun x : L => (x,x)) := fun _ _ h => congrArg Prod.fst h
  have hc : (Finset.univ.filter (fun x => x ∉ Set.range φ)).card =
      Fintype.card L - Fintype.card U := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_subtype_compl]
    exact congrArg (Fintype.card L - ·)
      (Fintype.card_congr (Equiv.ofInjective φ φ.injective)).symm
  unfold add
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (pair_inj φ),
      Finset.card_image_of_injective _ hdiag]
  · exact congrArg (G.card + ·) hc
  rw [Finset.disjoint_left]
  intro e he hd
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp hd
  exact (Finset.mem_filter.mp hx).2 ⟨a.1,(congrArg Prod.fst heq).symm⟩

theorem add_perfect
    (h : ∃ Q ⊆ G, IsMatching Q ∧ Q.card = Fintype.card U) :
    ∃ Q ⊆ add φ G, IsMatching Q ∧ Q.card = Fintype.card L := by
  obtain ⟨Q,hq,hm,hc⟩ := h
  refine ⟨add φ Q,add_subset φ hq,add_matching φ hm,?_⟩
  rw [add_card φ Q,hc,Nat.add_sub_of_le (Fintype.card_le_of_injective _ φ.injective)]

end image

section restriction
variable [Fintype U]
variable {G : Finset (U × U)} {Q : Finset (L × L)}

def pull (Q : Finset (L × L)) : Finset (U × U) :=
  Finset.univ.filter (fun e => pair φ e ∈ Q)

theorem mem_pull {e : U × U} :
    e ∈ pull φ Q ↔ (φ e.1,φ e.2) ∈ Q := by
  unfold pull
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨Finset.mem_univ _,h⟩⟩

theorem pull_matching (hm : IsMatching Q) : IsMatching (pull φ Q) := by
  constructor
  · intro e he f hf h
    exact pair_inj φ (hm.1 ((mem_pull φ).mp he) ((mem_pull φ).mp hf) (congrArg φ h))
  · intro e he f hf h
    exact pair_inj φ (hm.2 ((mem_pull φ).mp he) ((mem_pull φ).mp hf) (congrArg φ h))

theorem pull_subset [Fintype L] (h : Q ⊆ add φ G) : pull φ Q ⊆ G :=
  fun _ he => (mem_pair φ).mp (h ((mem_pull φ).mp he))

theorem pull_card [Fintype L] (h : Q ⊆ add φ G) :
    Q.card + Fintype.card U ≤ (pull φ Q).card + Fintype.card L := by
  have hq : Q ⊆ add φ (pull φ Q) := by
    intro e he
    apply (mem_add φ).mpr
    rcases (mem_add φ).mp (h he) with ⟨u,v,_,rfl⟩ | hd
    · exact Or.inl ⟨u,v,(mem_pull φ).mpr he,rfl⟩
    · exact Or.inr hd
  have hc := Finset.card_le_card hq
  rw [add_card] at hc
  have le := Fintype.card_le_of_injective _ φ.injective
  omega

end restriction
end
end Matching.Graph.Pad
