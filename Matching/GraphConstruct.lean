import Matching.Graph

/-!
# Recursive construction and its decoder

The decoder only knows the observed edges and two sets of permitted
ports. The first set for a child is determined by the observed entrance
connectors from permitted parent entrances. The second set is determined
by the exit connectors in the same way. If either set is empty, the
child contributes no claims.
-/

namespace Matching.Graph
noncomputable section
open scoped Classical

variable {s : ℕ} {I D Y P J A Z T W V B : Type}

def pick (f : Z → Prop) : Option Z :=
  if h : ∃ z, f z then some h.choose else none

def center (H : Ports 1 I D Y P) [AddGroup Z] (t : Y → I → Z)
    (x y : (P × Z) ⊕ Empty) : Prop :=
  ∃ i d b, x = .inl (H.enter i d, b) ∧
    y = .inl (H.exit i d, b + t (H.child i d) i)

/-- Reading a central edge requires only the endpoints. -/
def report (H : Ports 1 I D Y P) [AddGroup Z] (l r : P × Z → Prop)
    (o : ((P × Z) ⊕ Empty) → ((P × Z) ⊕ Empty) → Prop)
    (a : Y) (z : Z) : Prop :=
  ∃ i d b, H.child i d = a ∧ l (H.enter i d,b) ∧ r (H.exit i d,b+z) ∧
    o (.inl (H.enter i d,b)) (.inl (H.exit i d,b+z))

def bottom (Z : Type) [AddGroup Z] (H : Ports 1 I D Y P) :
    Network I Y Z (Y → I → Z) (P × Z) Empty (D × Z) where
  enter i v := (H.enter i v.1, v.2)
  exit i v := (H.exit i v.1, v.2)
  enter_inj i _ _ h :=
    Prod.ext (H.enter_inj i (congrArg Prod.fst h)) (congrArg (@Prod.snd P Z) h)
  exit_inj i _ _ h :=
    Prod.ext (H.exit_inj i (congrArg Prod.fst h)) (congrArg (@Prod.snd P Z) h)
  disjoint i _ _ h := H.disjoint i _ _ (congrArg Prod.fst h)
  wire t j x y := j = 0 ∧ center H t x y
  look i t y := t y i
  decode l r o a := pick (report H l r o a)
  mark x a b := ∃ i d, H.child i d = a ∧ x = .inl (H.enter i d,b)

abbrev Interior (Y W V : Type) := Y × Node W V
abbrev State (P B Y W V : Type) := (P × B) ⊕ Interior Y W V
abbrev Obs (P B Y W V : Type) :=
  State P B Y W V → State P B Y W V → Prop

/-- Entering a child uses its first array. -/
def down (H : Ports s I D Y P) (g : Network J A Z T W V B)
    (f : Y → I → J) (x x' : State P B Y W V) : Prop :=
  ∃ i d b, x = .inl (H.enter i d,b) ∧
    x' = .inr (H.child i d, src (.inl (g.enter (f (H.child i d) i) b)))

/-- Returning from a child uses its second array. -/
def up (H : Ports s I D Y P) (g : Network J A Z T W V B)
    (f : Y → I → J) (x x' : State P B Y W V) : Prop :=
  ∃ i d b, x = .inr (H.child i d, dst (.inl (g.exit (f (H.child i d) i) b))) ∧
    x' = .inl (H.exit i d,b)

def liftWire (g : Network J A Z T W V B) (t : Y → T) (k : ℕ)
    (x x' : State P B Y W V) : Prop :=
  ∃ y a b, x = .inr (y, src a) ∧ x' = .inr (y, dst b) ∧ g.wire (t y) k a b

def inSet (l : P × B → Prop) (o : Obs P B Y W V) (y : Y) (w : W) : Prop :=
  ∃ p, l p ∧ o (.inl p) (.inr (y, src (.inl w)))

def outSet (r : P × B → Prop) (o : Obs P B Y W V) (y : Y) (w : W) : Prop :=
  ∃ p, r p ∧ o (.inr (y, dst (.inl w))) (.inl p)

def used (l r : P × B → Prop) (o : Obs P B Y W V) (y : Y) : Prop :=
  (∃ w, inSet l o y w) ∧ (∃ w, outSet r o y w)

def inner (o : Obs P B Y W V) (y : Y) (x x' : W ⊕ V) : Prop :=
  o (.inr (y, src x)) (.inr (y, dst x'))

/-- All rows share a single child copy at each label. -/
def step (H : Ports s I D Y P) (g : Network J A Z T W V B) :
    Network I (Y × A) Z ((Y → I → J) × (Y → T))
      (P × B) (Interior Y W V) (D × B) where
  enter i v := (H.enter i v.1, v.2)
  exit i v := (H.exit i v.1, v.2)
  enter_inj i _ _ h :=
    Prod.ext (H.enter_inj i (congrArg Prod.fst h)) (congrArg (@Prod.snd P B) h)
  exit_inj i _ _ h :=
    Prod.ext (H.exit_inj i (congrArg Prod.fst h)) (congrArg (@Prod.snd P B) h)
  disjoint i _ _ h := H.disjoint i _ _ (congrArg Prod.fst h)
  wire t k x y := match k with
    | 0 => down H g t.1 x y ∨ up H g t.1 x y
    | k+1 => liftWire g t.2 k x y
  look i t a := g.look (t.1 a.1 i) (t.2 a.1) a.2
  decode l r o a :=
    if used l r o a.1 then
      g.decode (inSet l o a.1) (outSet r o a.1) (inner o a.1) a.2
    else none
  mark x a b := ∃ v, x = .inr (a.1,src v) ∧ g.mark v a.2 b

end
end Matching.Graph
