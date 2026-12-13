import Matching.GraphConstruct

/-! # Central arcs and the hidden symbols -/

namespace Matching.Graph
noncomputable section
open scoped Classical

variable {I D Y P Z : Type}

private theorem pick_sound {f : Z → Prop} {z : Z} (h : pick f = some z) : f z := by
  unfold pick at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · contradiction

private theorem pick_of_exists {f : Z → Prop} (h : ∃ z, f z) : ∃ z, pick f = some z := by
  exact ⟨h.choose, dite_eq_left h⟩

variable (Z : Type) [AddGroup Z] (H : Ports 1 I D Y P)

/-- The matching at an active bottom port is a translation on the tracks. -/
private def shifts (f : D → Z) : (D × Z) ≃ (D × Z) where
  toFun a := (a.1, a.2 + f a.1)
  invFun a := (a.1, a.2 - f a.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

theorem bottom_packed : (bottom Z H).Packed := by
  intro i t
  refine ⟨Equiv.sumCongr (shifts Z fun d => t (H.child i d) i)
    (Equiv.refl Empty), ?_⟩
  rintro (⟨d,b⟩ | v)
  · exact Or.inl ⟨0,rfl,i,d,b,rfl,rfl⟩
  · cases v

theorem bottom_extracts : (bottom Z H).Extracts := by
  intro i t l r o hl hr legit
  constructor
  · intro y z hz
    obtain ⟨j,d,b,rfl,hlb,hrb,hobs⟩ := pick_sound (f := report H l r o y) hz
    obtain ⟨⟨a,_⟩,he⟩ := hl _ hlb
    obtain ⟨⟨a',_⟩,hx⟩ := hr _ hrb
    have he' : H.enter j d = H.enter i a := congrArg Prod.fst he
    have hx' : H.exit j d = H.exit i a' := congrArg Prod.fst hx
    have hji : j = i := (H.check (fun _ => rfl) rfl he' hx').1
    subst j
    obtain ⟨_,_,k,e,c,h1,h2⟩ := legit _ _ hobs
    have p1 : (H.enter i d,b) = (H.enter k e,c) := Sum.inl.inj h1
    have p2 : (H.exit i d,b+z) = (H.exit k e,c + t (H.child k e) k) :=
      Sum.inl.inj h2
    obtain ⟨rfl, rfl⟩ := H.both_unique (congrArg Prod.fst p1) (congrArg Prod.fst p2)
    have hbc := congrArg Prod.snd p1
    change b = c at hbc
    subst c
    exact add_left_cancel (a := b) (congrArg Prod.snd p2).symm
  · refine ⟨fun _ => False, ?_⟩
    intro x y hobs hx hy
    obtain ⟨_,_,j,d,b,h1,h2⟩ := legit _ _ hobs
    subst x y
    have hex : ∃ z, report H l r o (H.child j d) z :=
      ⟨t (H.child j d) j, j,d,b,rfl,hx,hy,hobs⟩
    obtain ⟨z,hz⟩ := pick_of_exists hex
    exact ⟨H.child j d,z,b,hz,j,d,rfl,rfl⟩

theorem bottom_valid : (bottom Z H).Valid 1 := by
  refine ⟨?_,?_,?_,?_,bottom_packed Z H,bottom_extracts Z H⟩
  · rintro t j x y ⟨_,i,d,b,rfl,rfl⟩ h
    exact H.disjoint i d d (congrArg Prod.fst (Sum.inl.inj h))
  · rintro t j k x y ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro t j x y ⟨rfl,_⟩
    exact Nat.zero_lt_succ _
  · rintro x x' a b ⟨i,d,h,rfl⟩ ⟨j,e,h',rfl⟩
    rw [H.bottom_rev rfl (h.trans h'.symm)]

end
end Matching.Graph
