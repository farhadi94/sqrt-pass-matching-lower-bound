import Matching.Graph
import Matching.CommBase
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Nodup

/-!
# Insertion-only matching with a public maximal matching

There are n labels on each side. The stream is a list of distinct ordered
pairs. The graph is promised to have a perfect matching. A public maximal
matching can influence the whole program. The algorithm has to produce
edges of the graph, and is allowed arbitrary computation.
-/

namespace Matching
open Graph
open scoped Classical
noncomputable section

abbrev Edge (U : Type) := U × U

structure Legal {U : Type} [Fintype U] (pub : Finset (Edge U)) (xs : List (Edge U)) : Prop where
  distinct : xs.Nodup
  perfect : ∃ Q ⊆ xs.toFinset, IsMatching Q ∧ Q.card = Fintype.card U
  public_sub : pub ⊆ xs.toFinset
  public_match : IsMatching pub
  maximal : ∀ e ∈ xs.toFinset, e.1 ∈ pub.image Prod.fst ∨ e.2 ∈ pub.image Prod.snd

def Success {U : Type} [Fintype U] (ε : ℝ) (xs : List (Edge U))
    (Q : Finset (Edge U)) : Prop :=
  Q ⊆ xs.toFinset ∧ IsMatching Q ∧ (1-ε) * Fintype.card U ≤ (Q.card : ℝ)

/-- A deterministic machine with a state transition on each edge and on
each end-of-pass marker. It reports a set of edges at the end. -/
structure Machine (U σ : Type) where
  start : σ
  read : σ → Edge U → σ
  eof : σ → σ
  output : σ → Finset (Edge U)

def Machine.run {U σ : Type} (m : Machine U σ) (p : ℕ) (xs : List (Edge U)) : σ :=
  (List.replicate p xs).foldl (fun s l => m.eof (l.foldl m.read s)) m.start

/-- A finite mixture of arbitrary deterministic machines. Coin weights are
arbitrary real numbers. The public matching is available before the run. -/
structure Algorithm (U σ : Type) where
  Coin : Type
  [finite : Fintype Coin]
  mass : Coin → ℝ
  nonneg : ∀ r, 0 ≤ mass r
  total : ∑ r, mass r = 1
  scan : Finset (Edge U) → Coin → Machine U σ

attribute [instance] Algorithm.finite

def Algorithm.Works {U σ : Type} [Fintype U] (a : Algorithm U σ)
    (p : ℕ) (ε ρ : ℝ) : Prop :=
  ∀ pub xs, Legal pub xs →
    ρ ≤ ∑ r, a.mass r * (if Success ε xs
      ((a.scan pub r).output ((a.scan pub r).run p xs)) then (1 : ℝ) else 0)

/-- Possibility at a given space budget, with n vertices on each side. -/
def Possible (p n s : ℕ) (ε ρ : ℝ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ), Fintype.card σ ≤ 2^s ∧
    ∃ a : Algorithm (Fin n) σ, a.Works p ε ρ

end
end Matching
