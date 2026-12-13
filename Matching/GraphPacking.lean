import Matching.GraphConstruct

/-!
# Saturating a subtree

For each selected child the permutation consists of three pieces. It sends
the parent's input block into the child's entrance block, follows the
child's permutation, and sends its exit block to the parent's output.
Everything outside these disjoint pieces uses a split pair.
-/

namespace Matching.Graph
noncomputable section
open scoped Classical

variable {s : ℕ} {I D Y P J A Z T W V B : Type}

namespace Packing

/-- Parent block, child entrance, child exit and child interior. -/
abbrev Slots (B V : Type) := B ⊕ B ⊕ (B ⊕ V)

def incoming : B ⊕ V → Slots B V
  | .inl b => .inr (.inl b)
  | .inr v => .inr (.inr (.inr v))

def permFwd (e : Equiv.Perm (B ⊕ V)) : Slots B V → Slots B V
  | .inl b => .inr (.inl b)
  | .inr (.inl b) => .inr (.inr (e (.inl b)))
  | .inr (.inr (.inl b)) => .inl b
  | .inr (.inr (.inr v)) => .inr (.inr (e (.inr v)))

def permBack (e : Equiv.Perm (B ⊕ V)) : Slots B V → Slots B V
  | .inl b => .inr (.inr (.inl b))
  | .inr (.inl b) => .inl b
  | .inr (.inr x) => incoming (e.symm x)

theorem permFwd_incoming (e : Equiv.Perm (B ⊕ V)) (x : B ⊕ V) :
    permFwd e (incoming x) = .inr (.inr (e x)) := by
  cases x <;> rfl

def perm (e : Equiv.Perm (B ⊕ V)) : Equiv.Perm (Slots B V) where
  toFun := permFwd e
  invFun := permBack e
  left_inv := by
    rintro (b | b | b | v)
    · rfl
    · simp [permFwd,permBack,incoming]
    · rfl
    · simp [permFwd,permBack,incoming]
  right_inv := by
    rintro (b | b | x)
    · rfl
    · rfl
    · change permFwd e (incoming (e.symm x)) = _
      rw [permFwd_incoming, Equiv.apply_symm_apply]

def allPerm (e : D → Equiv.Perm (B ⊕ V)) : Equiv.Perm (D × Slots B V) where
  toFun a := (a.1, perm (e a.1) a.2)
  invFun a := (a.1, (perm (e a.1)).symm a.2)
  left_inv a := Prod.ext rfl ((perm (e a.1)).symm_apply_apply a.2)
  right_inv a := Prod.ext rfl ((perm (e a.1)).apply_symm_apply a.2)

variable (H : Ports s I D Y P) (g : Network J A Z T W V B)
    (f : Y → I → J) (i : I)

/-- Position of a slot in the parent's permutation. -/
def pos : D × Slots B V → (D × B) ⊕ Interior Y W V
  | (d, .inl b) => .inl (d,b)
  | (d, .inr (.inl b)) =>
      .inr (H.child i d,.inl (.inl (g.enter (f (H.child i d) i) b)))
  | (d, .inr (.inr (.inl b))) =>
      .inr (H.child i d,.inr (g.exit (f (H.child i d) i) b))
  | (d, .inr (.inr (.inr v))) =>
      .inr (H.child i d,.inl (.inr v))

theorem pos_inj : Function.Injective (pos H g f i) := by
  rintro ⟨d,(b|b|b|v)⟩ ⟨d',(b'|b'|b'|v')⟩ h <;> simp [pos] at h
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  · obtain ⟨hd,hb⟩ := h
    obtain rfl := H.child_inj i hd
    obtain rfl := g.enter_inj _ hb
    rfl
  · obtain ⟨hd,hb⟩ := h
    obtain rfl := H.child_inj i hd
    obtain rfl := g.exit_inj _ hb
    rfl
  · obtain ⟨hd,rfl⟩ := h
    obtain rfl := H.child_inj i hd
    rfl

theorem exit_pos (d : D) (w : B ⊕ V) :
    Network.place ((step H g).exit i) (pos H g f i (d,.inr (.inr w))) =
      .inr (H.child i d,dst (Network.place (g.exit (f (H.child i d) i)) w)) := by
  cases w <;> rfl

theorem available_lift {t : Y → T} {y : Y} {a b : W ⊕ V}
    (ha : g.available (t y) a b) :
    (step H g).available (f,t) (.inr (y,src a)) (.inr (y,dst b)) := by
  rcases ha with ⟨k,hw⟩ | ⟨v,rfl,rfl⟩
  · exact Or.inl ⟨k+1,y,a,b,rfl,rfl,hw⟩
  · exact Or.inr ⟨(y, .inl (.inr v)),rfl,rfl⟩

theorem use_child {t : Y → T} (d : D) (e : Equiv.Perm (B ⊕ V))
    (he : ∀ x, g.available (t (H.child i d))
      (Network.place (g.enter (f (H.child i d) i)) x)
      (Network.place (g.exit (f (H.child i d) i)) (e x)))
    (x : B ⊕ V) :
    (step H g).available (f,t)
      (Network.place ((step H g).enter i) (pos H g f i (d, incoming x)))
      (Network.place ((step H g).exit i) (pos H g f i (d, .inr (.inr (e x))))) := by
  rw [exit_pos]
  have lift := available_lift H g f (t := t) (he x)
  cases x <;> exact lift

end Packing

open Packing in
theorem step_packed (H : Ports s I D Y P) (g : Network J A Z T W V B)
    (hg : g.Packed) : (step H g).Packed := by
  rintro i ⟨f,t⟩
  have hx (d : D) := hg (f (H.child i d) i) (t (H.child i d))
  let e (d : D) := (hx d).choose
  let φ := Equiv.ofInjective (pos H g f i) (pos_inj H g f i)
  refine ⟨(allPerm e).extendDomain φ, ?_⟩
  intro x
  by_cases h : x ∈ Set.range (pos H g f i)
  · obtain ⟨a,rfl⟩ := h
    have hh : (allPerm e).extendDomain φ (pos H g f i a) =
        pos H g f i (allPerm e a) :=
      Equiv.Perm.extendDomain_apply_image _ φ a
    rw [hh]
    obtain ⟨d,(b|b|b|v)⟩ := a
    · exact Or.inl ⟨0,Or.inl ⟨i,d,b,rfl,rfl⟩⟩
    · exact use_child H g f i (t := t) d (e d) (hx d).choose_spec (.inl b)
    · exact Or.inl ⟨0,Or.inr ⟨i,d,b,rfl,rfl⟩⟩
    · exact use_child H g f i (t := t) d (e d) (hx d).choose_spec (.inr v)
  · rw [Equiv.Perm.extendDomain_apply_not_subtype _ φ h]
    rcases x with ⟨d,b⟩ | v
    · exact (h ⟨(d, .inl b), rfl⟩).elim
    · exact Or.inr ⟨v,rfl,rfl⟩

end
end Matching.Graph
