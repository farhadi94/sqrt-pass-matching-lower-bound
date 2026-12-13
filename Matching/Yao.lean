import Matching.Model
import Matching.CommAvg

/-!
# Fixing the coins

For a common public matching, every input in the distribution is tested
against the same mixture of deterministic machines. Interchanging two
finite sums gives a single machine with at least the required success
probability over the input.
-/

namespace Matching
open Comm
open scoped Classical

theorem fix_coin {Ω Coin : Type} [Fintype Ω] [Nonempty Ω] [Fintype Coin]
    (mass : Coin → ℝ) (hnn : ∀ r, 0 ≤ mass r) (ht : ∑ r, mass r = 1)
    (P : Coin → Ω → Prop) (ρ : ℝ)
    (h : ∀ x, ρ ≤ ∑ r, mass r * (if P r x then (1 : ℝ) else 0)) :
    ∃ r, ρ ≤ prob (P r) := by
  have hne : (Finset.univ : Finset Coin).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ (fun u => prob (P u)) hne
  refine ⟨r,?_⟩
  calc
    ρ ≤ avg (fun x => ∑ u, mass u * (if P u x then (1:ℝ) else 0)) := le_avg h
    _ = ∑ u, mass u * prob (P u) := by
      rw [avg_sum (fun x u => mass u * (if P u x then (1:ℝ) else 0))]
      simp only [avg_mul,prob]
    _ ≤ ∑ u, mass u * prob (P r) :=
      Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hr u hu) (hnn u)
    _ = prob (P r) := by rw [← Finset.sum_mul,ht,one_mul]

/-- A single fixed machine suffices on the uniform hard distribution. -/
theorem fix_coins {U σ Ω : Type} [Fintype U] [Fintype Ω] [Nonempty Ω]
    {a : Algorithm U σ} {p : ℕ} {ε ρ : ℝ}
    (h : a.Works p ε ρ) (pub : Finset (Edge U)) (xs : Ω → List (Edge U))
    (hx : ∀ x, Legal pub (xs x)) :
    ∃ m : Machine U σ, ρ ≤ prob (fun x => Success ε (xs x) (m.output (m.run p (xs x)))) := by
  let P (r : a.Coin) (x : Ω) :=
    Success ε (xs x) ((a.scan pub r).output ((a.scan pub r).run p (xs x)))
  obtain ⟨r,hr⟩ := fix_coin a.mass a.nonneg a.total P ρ (fun x => h pub (xs x) (hx x))
  exact ⟨a.scan pub r,hr⟩

end Matching
