import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Finite communication game

The sample space, addresses, and symbols are finite types.  The sample space
and address are independent uniform draws.  A table and its complement are
represented by a product equivalence.  This choice lets the argument ignore
the nesting of the original input tuples.
-/

namespace Matching.Comm

noncomputable section

/-- Uniform average over a finite type. -/
def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card Ω

/-- Probability of a predicate under the uniform distribution. -/
def prob {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact avg fun x => if P x then 1 else 0

/-- Replace the first coordinate of \(x\) by that of \(y\). -/
def swapIn {Ω D R : Type} (e : Ω ≃ D × R) (x y : Ω) : Ω :=
  e.symm ((e y).1, (e x).2)

/-- An upper bound on the advantage of any test with values in \([0,1]\).
The first argument is the transcript, and the second is the lookup at the
sampled address. -/
def BiasLE {Ω W I U : Type} [Fintype Ω] [Fintype W] [Fintype I]
    (T : Ω → U) (J : Ω → W → I) (δ : ℝ) : Prop :=
  ∀ g : U → W → I → ℝ, (∀ t w i, 0 ≤ g t w i ∧ g t w i ≤ 1) →
    (avg fun x => avg fun w => g (T x) w (J x w)) ≤
      (avg fun x => avg fun w => avg fun i => g (T x) w i) + δ

/-- The output makes at least \(k\) claims and all of them are correct. -/
def Good {W I : Type} [Fintype W] (k : ℕ) (claim : W → Option I)
    (Ztrue : W → I) : Prop :=
  k ≤ (Finset.univ.filter fun w => (claim w).isSome).card ∧
  ∀ w z, claim w = some z → Ztrue w = z

end
end Matching.Comm
