import Matching.GraphValid
import Matching.GraphPublic

/-!
# Decoding a large matching

Each leaf corresponds to one inactive root vertex. Each interior state
contributes one covered copy according to the recursive cut. The only
remaining edges can be indexed by a reported address and one track.
Injectivity of the two projections of a matching prevents double spending
of any of these indices.
-/

namespace Matching.Graph
noncomputable section
open scoped Classical

variable {I A Z T P V B : Type} {p : ℕ}

private theorem charge_count {U C : Type} [Fintype C]
    (Q : Finset (U × U)) (R : U × U → C → Prop)
    (ex : ∀ e ∈ Q, ∃ x, R e x)
    (unique : ∀ e ∈ Q, ∀ e' ∈ Q, ∀ x, R e x → R e' x → e = e') :
    Q.card ≤ Fintype.card C := by
  let pay (e : ↥Q) := (ex e.val e.property).choose
  have hinj : Function.Injective pay := by
    intro e e' h
    have he : R e.val (pay e) := (ex e.val e.property).choose_spec
    rw [h] at he
    exact Subtype.ext (unique _ e.property _ e'.property _ he
      (ex e'.val e'.property).choose_spec)
  rw [← Fintype.card_coe Q]
  exact Fintype.card_le_of_injective _ hinj

namespace Network
variable [Fintype P] [Fintype V] [Fintype B]
variable {g : Network I A Z T P V B} {i : I} {t : T}
  {Q : Finset (Side P V B × Side P V B)}

private theorem leaf_left {a : Leaf P B} {y : Side P V B}
    (he : (.inr a,y) ∈ g.graph i t) : y = .inl (.inl (g.leafOut i a)) := by
  obtain ⟨_ | k,h⟩ := g.mem_graph.mp he
  · change g.fixed i (.inr a) y at h
    rcases h with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨v,h,hv⟩
    · cases h
    · cases h
    · cases h
      exact hv
  · obtain ⟨_,_,h,_⟩ := h
    cases h

private theorem leaf_right {a : Leaf P B} {x : Side P V B}
    (he : (x,.inr a) ∈ g.graph i t) : x = .inl (.inl (g.leafIn i a)) := by
  obtain ⟨_ | k,h⟩ := g.mem_graph.mp he
  · change g.fixed i x (.inr a) at h
    rcases h with ⟨_,_,h⟩ | ⟨v,hv,h⟩ | ⟨_,_,h⟩
    · cases h
    · cases h
      exact hv
    · cases h
  · obtain ⟨_,_,_,h,_⟩ := h
    cases h

abbrev Claimed (c : A → Option Z) := {a : A // (c a).isSome}
private abbrev Budget (P V B : Type) [Fintype P] [Fintype B] (c : A → Option Z) :=
  V ⊕ Leaf P B ⊕ Leaf P B ⊕ (Z × Claimed c)

/-- The first three summands are paid by the reference matching, the last
one by decoded symbols. -/
private def charges (g : Network I A Z T P V B) (i : I) (c : V → Prop)
    (claim : A → Option Z) (e : Side P V B × Side P V B) :
    Budget P V B claim → Prop
  | .inl v =>
      (c v ∧ e.1 = .inl (.inr v)) ∨ (¬ c v ∧ e.2 = .inl (.inr v))
  | .inr (.inl a) => e.1 = .inl (.inl (g.leafIn i a))
  | .inr (.inr (.inl a)) => e.2 = .inl (.inl (g.leafOut i a))
  | .inr (.inr (.inr (b,a))) => ∃ x, e.1 = .inl x ∧ g.mark x a.val b

omit [Fintype V] in
private theorem charges_unique (hg : g.Valid p) (hm : IsMatching Q)
    (i : I) (c : V → Prop) (cl : A → Option Z) :
    ∀ e ∈ Q, ∀ e' ∈ Q, ∀ w, charges g i c cl e w → charges g i c cl e' w → e=e' := by
  rintro e he f hf (v|a|a|⟨b,a⟩) h h'
  · rcases h with ⟨hc,h⟩ | ⟨hc,h⟩ <;> rcases h' with ⟨hd,h'⟩ | ⟨hd,h'⟩
    · exact hm.1 he hf (h.trans h'.symm)
    · exact (hd hc).elim
    · exact (hc hd).elim
    · exact hm.2 he hf (h.trans h'.symm)
  · exact hm.1 he hf (Eq.trans h (Eq.symm h'))
  · exact hm.2 he hf (Eq.trans h (Eq.symm h'))
  · obtain ⟨x,h1,h2⟩ := h
    obtain ⟨x',h1',h2'⟩ := h'
    have hx := hg.mark_unique h2 h2'
    subst x'
    exact hm.1 he hf (h1.trans h1'.symm)

private theorem charges_exist (hs : Q ⊆ g.graph i t)
    (c : V → Prop) (hc : ∀ x y, observe Q x y →
      Sum.elim (· ∈ Set.range (g.enter i)) (fun v => ¬ c v) x →
      Sum.elim (· ∈ Set.range (g.exit i)) c y →
      ∃ a z b, g.claim i Q a = some z ∧ g.mark x a b) :
    ∀ e ∈ Q, ∃ w, charges g i c (g.claim i Q) e w := by
  rintro ⟨x|a,y⟩ he
  · cases y with
    | inr a =>
      exact ⟨.inr (.inl a),leaf_right (hs he)⟩
    | inl y =>
      by_cases hx : Sum.elim (· ∈ Set.range (g.enter i)) (fun v => ¬ c v) x
      · by_cases hy : Sum.elim (· ∈ Set.range (g.exit i)) c y
        · have hne : x ≠ y := by
            intro heq
            subst y
            cases x with
            | inl w =>
              obtain ⟨b,hb⟩ := hx
              obtain ⟨b',hb'⟩ := hy
              exact g.disjoint i b b' (hb.trans hb'.symm)
            | inr v => exact hx hy
          obtain ⟨a,z,b,hz,hb⟩ := hc _ _ ⟨he,hne⟩ hx hy
          let a' : Claimed (g.claim i Q) := ⟨a,by simp [hz]⟩
          exact ⟨.inr (.inr (.inr (b,a'))),x,rfl,hb⟩
        · cases y with
          | inl w =>
            obtain ⟨a,ha⟩ := exists_leaf _ (g.exit_inj i) w hy
            exact ⟨.inr (.inr (.inl a)),congrArg (fun z => Sum.inl (Sum.inl z)) ha⟩
          | inr v => exact ⟨.inl v,Or.inr ⟨hy,rfl⟩⟩
      · cases x with
        | inl w =>
          obtain ⟨a,ha⟩ := exists_leaf _ (g.enter_inj i) w hx
          exact ⟨.inr (.inl a),congrArg (fun z => Sum.inl (Sum.inl z)) ha⟩
        | inr v =>
          have hcv : c v := Classical.byContradiction hx
          exact ⟨.inl v,Or.inl ⟨hcv,rfl⟩⟩
  · exact ⟨.inr (.inr (.inl a)),leaf_left (hs he)⟩

theorem Valid.claim_correct (hg : g.Valid p) (hs : Q ⊆ g.graph i t) :
    ∀ a z, g.claim i Q a = some z → g.look i t a = z := by
  have hh := hg.extracts i t (Set.range (g.enter i)) (Set.range (g.exit i))
    (observe Q) (by rintro _ ⟨b,rfl⟩; exact ⟨b,rfl⟩)
    (by rintro _ ⟨b,rfl⟩; exact ⟨b,rfl⟩) (fun _ _ => g.obs_arc hs)
  exact hh.1

theorem Valid.claim_card [Fintype A] [Fintype Z]
    (hg : g.Valid p) (hs : Q ⊆ g.graph i t) (hm : IsMatching Q) :
    Q.card + Fintype.card B ≤ Fintype.card (Side P V B) +
       Fintype.card Z * (Finset.univ.filter (fun a => (g.claim i Q a).isSome)).card := by
  have hh := hg.extracts i t (Set.range (g.enter i)) (Set.range (g.exit i))
    (observe Q) (by rintro _ ⟨b,rfl⟩; exact ⟨b,rfl⟩)
    (by rintro _ ⟨b,rfl⟩; exact ⟨b,rfl⟩) (fun _ _ => g.obs_arc hs)
  obtain ⟨c,hc⟩ := hh.2
  have hq := charge_count Q (charges g i c (g.claim i Q))
    (charges_exist hs c hc) (charges_unique hg hm i c (g.claim i Q))
  have le := Fintype.card_le_of_injective (g.enter i) (g.enter_inj i)
  simp only [Budget,Claimed,Leaf,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_subtype] at hq
  simp only [Side,Leaf,Fintype.card_sum,Fintype.card_fin]
  omega

end Network
end
end Matching.Graph
