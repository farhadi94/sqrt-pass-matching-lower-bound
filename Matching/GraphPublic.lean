import Matching.GraphBlocks

/-!
# Perfect and public maximal matchings

The hidden row determines which boundary vertices receive degree-one
neighbors. The public equal-label matching is independent of that row.
-/

namespace Matching.Graph
noncomputable section
open scoped Classical

variable {I A Z T P V B : Type} {p : ℕ}

/-- Pairing two lists without repeated entries gives a matching. -/
theorem matching_of_injections {U X : Type} [Fintype X] (G : Finset (U × U))
    (L R : X → U) (hl : Function.Injective L) (hr : Function.Injective R)
    (he : ∀ a, (L a,R a) ∈ G) :
    ∃ Q ⊆ G, IsMatching Q ∧ Q.card = Fintype.card X := by
  let f (a : X) := (L a,R a)
  have hf : Function.Injective f := fun _ _ h => hl (congrArg Prod.fst h)
  refine ⟨Finset.univ.image f, ?_, ⟨?_,?_⟩, ?_⟩
  · intro e h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact he a
  · intro x hx y hy h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (hl h)
  · intro x hx y hy h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (hr h)
  · rw [Finset.card_image_of_injective _ hf,Finset.card_univ]

namespace Network
variable [Fintype P] [Fintype B]

theorem leaf_ne (f : B → P) (hf : Function.Injective f)
    (v : Leaf P B) (b : B) : (inactiveEquiv f hf v).val ≠ f b :=
  fun he => (inactiveEquiv f hf v).property ⟨b,he.symm⟩

theorem exists_leaf (f : B → P) (hf : Function.Injective f)
    (x : P) (hx : x ∉ Set.range f) :
    ∃ a, x = (inactiveEquiv f hf a).val := by
  refine ⟨(inactiveEquiv f hf).symm ⟨x,hx⟩,?_⟩
  rw [Equiv.apply_symm_apply]

/-- Partition a graph side into active boundary and interior, inactive
boundary, and the new leaves. -/
def fill (f : B → P) (hf : Function.Injective f) :
    (B ⊕ V) ⊕ Leaf P B ⊕ Leaf P B → Side P V B
  | .inl a => .inl (place f a)
  | .inr (.inl u) => .inl (.inl (inactiveEquiv f hf u).val)
  | .inr (.inr u) => .inr u

theorem fill_inj (f : B → P) (hf : Function.Injective f) :
    Function.Injective (fill (V := V) f hf) := by
  rintro ((b|v)|u|u) ((b'|v')|u'|u') h <;> simp [fill,place] at h
  · rw [hf h]
  · exact (leaf_ne f hf u' b h.symm).elim
  · rw [h]
  · exact (leaf_ne f hf u b' h).elim
  · rw [(inactiveEquiv f hf).injective (Subtype.ext h)]
  · rw [h]

variable [Fintype V] (g : Network I A Z T P V B)

theorem Packed.perfect {g : Network I A Z T P V B}
    (hg : g.Packed) (i : I) (t : T) :
    ∃ Q ⊆ g.graph i t, IsMatching Q ∧ Q.card = Fintype.card (Side P V B) := by
  obtain ⟨e,h⟩ := hg i t
  let E := Equiv.sumCongr e (Equiv.sumComm (Leaf P B) (Leaf P B))
  let L := fill (V := V) (g.enter i) (g.enter_inj i)
  let R := fill (V := V) (g.exit i) (g.exit_inj i) ∘ E
  have hr : Function.Injective R :=
    (fill_inj _ (g.exit_inj i)).comp E.injective
  have he : ∀ a, (L a,R a) ∈ g.graph i t := by
    rintro (a|u|u)
    · change (.inl (place (g.enter i) a),.inl (place (g.exit i) (e a))) ∈ g.graph i t
      rcases h a with hw | ⟨v,h₁,h₂⟩
      · exact g.mem_arc_graph hw
      · rw [h₁,h₂]
        exact g.mem_fixed_graph (Or.inl ⟨_,rfl,rfl⟩)
    · exact g.mem_fixed_graph (Or.inr (Or.inl ⟨u,rfl,rfl⟩))
    · exact g.mem_fixed_graph (Or.inr (Or.inr ⟨u,rfl,rfl⟩))
  obtain ⟨Q,hQ,hmatch,hcard⟩ :=
    matching_of_injections (g.graph i t) L R (fill_inj _ _) hr he
  refine ⟨Q,hQ,hmatch,hcard.trans ?_⟩
  have le := Fintype.card_le_of_injective (g.enter i) (g.enter_inj i)
  simp only [Side,Leaf,Fintype.card_sum,Fintype.card_fin]
  omega

theorem Valid.perfect {g : Network I A Z T P V B} (hg : g.Valid p) (i : I) (t : T) :
    ∃ Q ⊆ g.graph i t, IsMatching Q ∧ Q.card = Fintype.card (Side P V B) :=
  hg.packed.perfect i t

theorem mem_pub {e : Side P V B × Side P V B} :
    e ∈ pub P V B ↔ ∃ u, e.1 = .inl u ∧ e.2 = .inl u := by
  simp [pub]

theorem pub_isMatching : IsMatching (pub P V B) := by
  constructor <;> intro e he e' he' h <;>
    obtain ⟨v,h1,h2⟩ := mem_pub.mp he <;>
    obtain ⟨w,h3,h4⟩ := mem_pub.mp he'
  · have hv := h1.symm.trans (h.trans h3)
    exact Prod.ext h (h2.trans (hv.trans h4.symm))
  · have hv := h2.symm.trans (h.trans h4)
    exact Prod.ext (h1.trans (hv.trans h3.symm)) h

theorem pub_subset (i : I) (t : T) : pub P V B ⊆ g.graph i t :=
  fun _ h => g.mem_fixed_graph (Or.inl (mem_pub.mp h))

theorem pub_maximal [DecidableEq (Side P V B)] (i : I) (t : T) :
    ∀ e ∈ g.graph i t,
    e.1 ∈ (pub P V B).image Prod.fst ∨ e.2 ∈ (pub P V B).image Prod.snd := by
  rintro ⟨x | a,y⟩ he
  · exact Or.inl (Finset.mem_image.mpr
      ⟨(.inl x,.inl x),mem_pub.mpr ⟨x,rfl,rfl⟩,rfl⟩)
  · cases y with
    | inl x => exact Or.inr (Finset.mem_image.mpr
        ⟨(.inl x,.inl x),mem_pub.mpr ⟨x,rfl,rfl⟩,rfl⟩)
    | inr b =>
      obtain ⟨_|k,h⟩ := g.mem_graph.mp he
      · rcases h with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,_,h⟩ <;> cases h
      · obtain ⟨_,_,h,_⟩ := h
        cases h

end Network
end
end Matching.Graph
