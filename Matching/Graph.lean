import Matching.Ports
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Defs

/-!
# Graph interface for the one-label proof

A network is the open directed graph of a subtree.  The source and sink
arrays have the same type P, but occur in different positions of an arc.
V indexes the internal states that will be split.  B indexes the active
boundary of a row.  Depth zero in `wire` denotes the local table.

For decoding, a matching can leave portions of either boundary unused.
A cut chooses one copy of each split state.  All the observed arcs that
miss the chosen copies must be accounted for by decoded symbols.
-/

namespace Matching.Graph
noncomputable section
open scoped Classical

variable {I A Z T P V B : Type}

/-- A finite matching is a set of pairs with no repeated coordinate. -/
def IsMatching {U : Type} (Q : Finset (U × U)) : Prop :=
  Set.InjOn Prod.fst (↑Q : Set (U × U)) ∧ Set.InjOn Prod.snd (↑Q : Set (U × U))

/-- Each side of the graph consists of the root array, the split interior
and one leaf for each inactive vertex of the opposite array. -/
abbrev Leaf (P B : Type) [Fintype P] [Fintype B] :=
  Fin (Fintype.card P - Fintype.card B)

abbrev Side (P V B : Type) [Fintype P] [Fintype B] :=
  (P ⊕ V) ⊕ Leaf P B

/-- Root ports, interior states and the arrays of a child. -/
abbrev Node (P V : Type) := (P ⊕ V) ⊕ P

def src : P ⊕ V → Node P V := Sum.inl
def dst : P ⊕ V → Node P V
  | .inl x => .inr x
  | .inr v => .inl (.inr v)

/-- The input `T` contains all tables in a subtree, excluding its initial row. -/
structure Network (I A Z T P V B : Type) where
  enter : I → B → P
  exit : I → B → P
  enter_inj : ∀ i, Function.Injective (enter i)
  exit_inj : ∀ i, Function.Injective (exit i)
  disjoint : ∀ i a b, enter i a ≠ exit i b
  wire : T → ℕ → P ⊕ V → P ⊕ V → Prop
  look : I → T → A → Z
  decode : (P → Prop) → (P → Prop) → (P ⊕ V → P ⊕ V → Prop) → A → Option Z
  mark : P ⊕ V → A → Z → Prop

namespace Network
variable (g : Network I A Z T P V B)

def arc (t : T) (x y : P ⊕ V) : Prop := ∃ j, g.wire t j x y

/-- Attach the actual boundary labels to the two sides of the index type. -/
def place (f : B → P) : B ⊕ V → P ⊕ V := Sum.map f id

/-- The internal matched pairs may be used in addition to directed arcs. -/
def available (t : T) (x y : P ⊕ V) : Prop :=
  g.arc t x y ∨ ∃ v, x = .inr v ∧ y = .inr v

/-- Every active boundary and every interior copy can be saturated. -/
def Packed : Prop :=
  ∀ (i : I) (t : T), ∃ e : (B ⊕ V) ≃ (B ⊕ V), ∀ a,
    g.available t (place (g.enter i) a) (place (g.exit i) (e a))

def active (f : B → P) (l : P → Prop) : Prop :=
  ∀ p, l p → ∃ b, p = f b

/-- One vertex per split pair is covered. For c v true cover the left copy. -/
def Cut (l r : P → Prop) (o : P ⊕ V → P ⊕ V → Prop) : Prop :=
  ∃ c : V → Prop, ∀ x y, o x y →
    Sum.elim l (fun v => ¬ c v) x → Sum.elim r c y →
    ∃ a z b, g.decode l r o a = some z ∧ g.mark x a b

def Extracts : Prop :=
  ∀ (i : I) (t : T) (l r : P → Prop) (o : P ⊕ V → P ⊕ V → Prop),
    active (g.enter i) l → active (g.exit i) r →
    (∀ x y, o x y → g.arc t x y) →
    (∀ a z, g.decode l r o a = some z → g.look i t a = z) ∧ g.Cut l r o

/-- The four structural properties needed by the streaming reduction. -/
structure Valid (p : ℕ) : Prop where
  off_diag : ∀ {t j x y}, g.wire t j x y → x ≠ y
  owner : ∀ {t j k x y}, g.wire t j x y → g.wire t k x y → j = k
  bound : ∀ {t j x y}, g.wire t j x y → j < p
  mark_unique : ∀ {x x' a b}, g.mark x a b → g.mark x' a b → x = x'
  packed : g.Packed
  extracts : g.Extracts

section closed
variable [Fintype P] [Fintype V] [Fintype B]

/-- A fixed enumeration supplies the correspondence between leaves and
inactive ports. No leaf label depends on the data. -/
def inactiveEquiv (f : B → P) (hf : Function.Injective f) :
    Leaf P B ≃ {x : P // ¬ x ∈ Set.range f} := by
  refine (Fintype.equivFinOfCardEq ?_).symm
  rw [Fintype.card_subtype_compl]
  exact congrArg (Fintype.card P - ·) (Fintype.card_congr (Equiv.ofInjective f hf)).symm

def leafIn (i : I) (v : Leaf P B) : P :=
  (inactiveEquiv (g.enter i) (g.enter_inj i) v).val

def leafOut (i : I) (v : Leaf P B) : P :=
  (inactiveEquiv (g.exit i) (g.exit_inj i) v).val

def fixed (i : I) (x y : Side P V B) : Prop :=
  (∃ u, x = .inl u ∧ y = .inl u) ∨
  (∃ a, x = .inl (.inl (g.leafIn i a)) ∧ y = .inr a) ∨
   ∃ a, x = .inr a ∧ y = .inl (.inl (g.leafOut i a))

def edgeAt (i : I) (t : T) (j : ℕ) (x y : Side P V B) : Prop :=
  match j with
  | 0 => g.fixed i x y
  | k+1 => ∃ a b, x = .inl a ∧ y = .inl b ∧ g.wire t k a b

def block (i : I) (t : T) (j : ℕ) : Finset (Side P V B × Side P V B) :=
  Finset.univ.filter (fun e => g.edgeAt i t j e.1 e.2)

def graph (i : I) (t : T) : Finset (Side P V B × Side P V B) :=
  Finset.univ.filter (fun e => ∃ j, g.edgeAt i t j e.1 e.2)

/-- Public matching of equal labels, distinct from the reference matching. -/
def pub (P V B : Type) [Fintype P] [Fintype V] [Fintype B] :
    Finset (Side P V B × Side P V B) :=
  Finset.univ.filter (fun e => ∃ u, e.1 = .inl u ∧ e.2 = .inl u)

def observe (Q : Finset (Side P V B × Side P V B)) (x y : P ⊕ V) : Prop :=
  (.inl x, .inl y) ∈ Q ∧ x ≠ y

def claim (i : I) (Q : Finset (Side P V B × Side P V B)) : A → Option Z :=
  g.decode (Set.range (g.enter i)) (Set.range (g.exit i)) (observe Q)

end closed
end Network
end
end Matching.Graph
