import Matching.GraphConstruct

/-!
# A cut version of the augmenting path argument

A reported symbol belongs to a child touched by observed connectors
on both sides.  The two checks certify the row used at that child.
The cut proof pays for every other observed edge with a split copy.

This also works when the incoming and outgoing ports used at a child
are strict subsets of its two active arrays. The decoder therefore never
has to guess the row of a child from a single port.
-/

namespace Matching.Graph
noncomputable section
open scoped Classical

variable {s : ℕ} {I D Y P J A Z T W V B : Type}

theorem src_inj : Function.Injective (src : W ⊕ V → Node W V) :=
  fun _ _ h => Sum.inl.inj h

theorem dst_inj : Function.Injective (dst : W ⊕ V → Node W V) := by
  rintro (x|v) (x'|v') h <;> simp [dst] at h <;> subst_vars <;> rfl

variable {H : Ports s I D Y P} {g : Network J A Z T W V B}
  {f : Y → I → J} {t : Y → T} {i : I}
  {l r : P × B → Prop} {o : Obs P B Y W V}

theorem arc_cases {x x' : State P B Y W V}
    (h : (step H g).arc (f,t) x x') :
    down H g f x x' ∨ up H g f x x' ∨
      ∃ y a b, x = .inr (y,src a) ∧ x' = .inr (y,dst b) ∧ g.arc (t y) a b := by
  obtain ⟨_ | k,h⟩ := h
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨y,a,b,h1,h2,hw⟩ := h
    exact Or.inr (Or.inr ⟨y,a,b,h1,h2,k,hw⟩)

namespace Decode

theorem inner_ok (legit : ∀ x x', o x x' → (step H g).arc (f,t) x x')
    (y : Y) (a b : W ⊕ V) (h : inner o y a b) : g.arc (t y) a b := by
  rcases arc_cases (legit _ _ h) with
    ⟨_,_,_,e,_⟩ | ⟨_,_,_,_,e⟩ | ⟨y',a',b',ex,ey,ha⟩
  · cases e
  · cases e
  · have he := Sum.inr.inj ex
    have he' := Sum.inr.inj ey
    have yy : y = y' := congrArg Prod.fst he
    have aa : a = a' := src_inj (congrArg Prod.snd he)
    have bb : b = b' := dst_inj (congrArg Prod.snd he')
    subst y' a' b'
    exact ha

/-- A pair of observed connectors with common child label forces both
child endpoints to be active for the intended next row. -/
theorem pair (hs : s ≠ 1) (hl : Network.active ((step H g).enter i) l)
    (hr : Network.active ((step H g).exit i) r)
    (legit : ∀ x x', o x x' → (step H g).arc (f,t) x x')
    {y : Y} {w w' : W} (h : inSet l o y w) (h' : outSet r o y w') :
    (∃ b, w = g.enter (f y i) b) ∧ (∃ b, w' = g.exit (f y i) b) := by
  obtain ⟨p,hp,ho⟩ := h
  obtain ⟨p',hp',ho'⟩ := h'
  obtain ⟨⟨d,_⟩,he⟩ := hl p hp
  obtain ⟨⟨d',_⟩,he'⟩ := hr p' hp'
  rcases arc_cases (legit _ _ ho) with
    ⟨j,c,b,h1,h2⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩
  · rcases arc_cases (legit _ _ ho') with
      ⟨_,_,_,e,_⟩ | ⟨k,c',b',h3,h4⟩ | ⟨_,_,_,_,e,_⟩
    · cases e
    · have hc : y = H.child j c := congrArg Prod.fst (Sum.inr.inj h2)
      have hc' : y = H.child k c' := congrArg Prod.fst (Sum.inr.inj h3)
      have hin : H.enter j c = H.enter i d :=
        congrArg Prod.fst ((Sum.inl.inj h1).symm.trans he)
      have hout : H.exit k c' = H.exit i d' :=
        congrArg Prod.fst ((Sum.inl.inj h4).symm.trans he')
      obtain ⟨hji,hki⟩ := H.check (fun h => (hs h).elim)
        (hc.symm.trans hc') hin hout
      subst j k
      constructor
      · refine ⟨b,?_⟩
        rw [hc]
        exact Sum.inl.inj (src_inj (congrArg Prod.snd (Sum.inr.inj h2)))
      · refine ⟨b',?_⟩
        rw [hc']
        exact Sum.inl.inj (dst_inj (congrArg Prod.snd (Sum.inr.inj h3)))
    · cases e
  · cases e
  · cases e

/-- The selected copies in a child cover its observed internal edges,
except for the rows actually reported by the global decoder. -/
theorem child (hs : s ≠ 1) (hg : g.Extracts)
    (hl : Network.active ((step H g).enter i) l)
    (hr : Network.active ((step H g).exit i) r)
    (legit : ∀ x x', o x x' → (step H g).arc (f,t) x x')
    (y : Y) :
    (∀ a z, (step H g).decode l r o (y,a) = some z →
      g.look (f y i) (t y) a = z) ∧
    ∃ c : V → Prop, ∀ x x', inner o y x x' →
      Sum.elim (inSet l o y) (fun v => ¬ c v) x →
      Sum.elim (outSet r o y) c x' →
      ∃ a z b, (step H g).decode l r o (y,a) = some z ∧ g.mark x a b := by
  by_cases hu : used l r o y
  · obtain ⟨⟨u,hu₁⟩,⟨v,hu₂⟩⟩ := hu
    have h1 : Network.active (g.enter (f y i)) (inSet l o y) :=
      fun _ h => (pair hs hl hr legit h hu₂).1
    have h2 : Network.active (g.exit (f y i)) (outSet r o y) :=
      fun _ h => (pair hs hl hr legit hu₁ h).2
    have h := hg (f y i) (t y) _ _ _ h1 h2 (inner_ok legit y)
    have hy : used l r o y := ⟨⟨u,hu₁⟩,⟨v,hu₂⟩⟩
    simp only [step, ite_eq_left hy]
    exact h
  · constructor
    · intro a z h
      simp [step,hu] at h
    · by_cases he : ∃ w, inSet l o y w
      · refine ⟨fun _ => False,?_⟩
        rintro x (w|v) _ _ h
        · exact (hu ⟨he,w,h⟩).elim
        · exact False.elim h
      · refine ⟨fun _ => True,?_⟩
        rintro (w|v) x _ h _
        · exact (he ⟨w,h⟩).elim
        · exact (show ¬ True from h) trivial |>.elim

/-- Cover an entrance on the right if it receives a permitted connector.
Cover an exit on the left if it sends one. -/
def color (l r : P × B → Prop) (o : Obs P B Y W V) (c : Y → V → Prop) :
    Interior Y W V → Prop
  | (y,.inl (.inl w)) => ¬ inSet l o y w
  | (y,.inl (.inr v)) => c y v
  | (y,.inr w) => outSet r o y w

end Decode

open Decode in
theorem step_extracts (H : Ports s I D Y P) (hs : s ≠ 1)
    (g : Network J A Z T W V B) (hg : g.Extracts) : (step H g).Extracts := by
  rintro i ⟨f,t⟩ l r o hl hr legit
  have cert (y : Y) := child (f := f) (t := t) hs hg hl hr legit y
  constructor
  · rintro ⟨y,a⟩ z hz
    exact (cert y).1 a z hz
  · let c (y : Y) := (cert y).2.choose
    refine ⟨color l r o c,?_⟩
    intro x y ho hx hy
    rcases arc_cases (legit _ _ ho) with
      ⟨j,d,b,h1,h2⟩ | ⟨j,d,b,h1,h2⟩ | ⟨u,a,b,h1,h2,_⟩
    · subst x y
      have hn : ¬ inSet l o (H.child j d) (g.enter (f (H.child j d) j) b) := hy
      exact (hn ⟨_,hx,ho⟩).elim
    · subst x y
      have hn : ¬ outSet r o (H.child j d) (g.exit (f (H.child j d) j) b) := hx
      exact (hn ⟨_,hy,ho⟩).elim
    · subst x y
      have hleft : Sum.elim (inSet l o u) (fun v => ¬ c u v) a := by
        cases a with
        | inl w => exact Classical.byContradiction (fun h => hx h)
        | inr v => exact hx
      have hright : Sum.elim (outSet r o u) (c u) b := by
        cases b <;> exact hy
      obtain ⟨a',z,b',hz,hm⟩ := (cert u).2.choose_spec a b ho hleft hright
      exact ⟨(u,a'),z,b',hz,a,rfl,hm⟩

end
end Matching.Graph
