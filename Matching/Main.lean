import Matching.Passes
import Matching.General
import Matching.Fractional
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The two theorems of the paper

These are the statements of Theorem 1.1 and Theorem 1.2, with success
probability 2/3. The algorithm only has to work on bipartite graphs with
N/2 vertices on each side and a perfect matching, so it knows the size of a
maximum matching. It also receives a maximal matching for free. The names
ending in integral and fractional refer to the kind of matching in the output.
The last two theorems concern algorithms that work on all simple graphs and
are told the size of a maximum matching.

Sharper bounds, for every constant success probability, are in
Matching.Passes and Matching.Fractional.
-/

namespace Matching
open Filter
open scoped Classical

/-- The space bound of Theorem 1.2. -/
noncomputable def spaceBound (c : ℝ) (p N : ℕ) : ℝ :=
  (N:ℝ) ^ (1 + c / Real.log (Real.log N) ^ p)

private theorem spaceBound_eq (c : ℝ) (p : ℕ) {N : ℕ} (hN : 0 < N) :
    spaceBound c p N = N * Real.exp (c * rate p N) := by
  have h : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [spaceBound, Real.rpow_add h, Real.rpow_one, Real.rpow_def_of_pos h]
  congr 2
  unfold rate
  ring

/-- A more accurate algorithm is also a less accurate one. -/
private theorem online_mono {p n s : ℕ} {ε ε' ρ : ℝ} (h : ε ≤ ε') :
    OnlinePossible p n s ε ρ → OnlinePossible p n s ε' ρ := by
  rintro ⟨σ, fσ, hs, a, ha⟩
  refine ⟨σ, fσ, hs, a, fun pub xs hx => (ha pub xs hx).trans ?_⟩
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (a.nonneg r)
  by_cases hg : Success ε xs ((a.scan pub r).result p xs)
  · have hg' : Success ε' xs ((a.scan pub r).result p xs) :=
      ⟨hg.1, hg.2.1, le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hg.2.2⟩
    rw [ite_eq_left hg, ite_eq_left hg']
  · rw [ite_eq_right hg]
    split <;> norm_num

/-- The common form of the space bound. The constant depends only on p. -/
private theorem space_online {p : ℕ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (ε : ℝ) (s : ℕ), ε ≤ 1 / (64 * (p:ℝ)^2) →
      OnlinePossible p (N/2) s ε (2/3) → spaceBound c p N ≤ s := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < 1 / (64 * (p:ℝ)^2) := by positivity
  have hgap : 1 / (64 * (p:ℝ)^2) * (4 * (p:ℝ)^2 - 1) < 1 := by
    rw [one_div_mul_eq_div, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨c, hc, main⟩ :=
    transfer (machine_space_bound hp h0 (by norm_num : (0:ℝ) < 2/3) hgap)
  refine ⟨c/4, by positivity, ?_⟩
  filter_upwards [half_bound p hc, tendsto_half.eventually main, eventually_gt_atTop 0]
    with N hn hl hpos ε s hε a
  rw [spaceBound_eq (c/4) p hpos]
  exact hn.trans (hl s (online_mono hε a))

private theorem many_passes {p : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : ⌈Real.sqrt (1/ε + 1) / 2⌉₊ ≤ p) : 1 / (8 * Real.sqrt ε) < p := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h1 : Real.sqrt (1/ε + 1) / 2 ≤ p := Nat.ceil_le.mp h
  have h2 : 1 / Real.sqrt ε ≤ Real.sqrt (1/ε + 1) := by
    rw [one_div, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by rw [one_div]; linarith)
  have h3 : 0 < 1 / Real.sqrt ε := by positivity
  have h4 : 1 / (8 * Real.sqrt ε) = 1 / Real.sqrt ε / 8 := by field_simp
  rw [h4]
  linarith

/-- Theorem 1.2 for algorithms that output a matching. -/
theorem space_integral {p : ℕ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (ε : ℝ) (s : ℕ), ε ≤ 1 / (64 * (p:ℝ)^2) →
      TapePossible p (N/2) s ε (2/3) → spaceBound c p N ≤ s := by
  obtain ⟨c, hc, bound⟩ := space_online hp
  refine ⟨c, hc, ?_⟩
  filter_upwards [bound] with N hN ε s hε a
  exact hN ε s hε (tape_to_online a)

/-- Theorem 1.2 for algorithms that output a fractional matching. -/
theorem space_fractional {p : ℕ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (ε : ℝ) (s : ℕ), ε ≤ 1 / (64 * (p:ℝ)^2) →
      FractionalPossible p (N/2) s ε (2/3) → spaceBound c p N ≤ s := by
  obtain ⟨c, hc, bound⟩ := space_online hp
  refine ⟨c, hc, ?_⟩
  filter_upwards [bound] with N hN ε s hε a
  exact hN ε s hε (tape_to_online (fractional_to_tape a))

/-- Theorem 1.1 for algorithms that output a matching. The space is at most
K N (log N)^a, where K and a may depend on ε. -/
theorem passes_integral {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1/3) (K : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p s : ℕ, (s:ℝ) ≤ K * N * (Real.log N)^a →
      TapePossible p (N/2) s ε (2/3) → 1 / (8 * Real.sqrt ε) < p := by
  filter_upwards [pass_lower_bound hε hsmall (by norm_num : (0:ℝ) < 2/3) K a] with N hN
  exact fun p s hs h => many_passes hε (hN p s hs h)

/-- Theorem 1.1 for algorithms that output a fractional matching. -/
theorem passes_fractional {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1/3) (K : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p s : ℕ, (s:ℝ) ≤ K * N * (Real.log N)^a →
      FractionalPossible p (N/2) s ε (2/3) → 1 / (8 * Real.sqrt ε) < p := by
  filter_upwards [fractional_pass_lower_bound hε hsmall (by norm_num : (0:ℝ) < 2/3) K a]
    with N hN
  exact fun p s hs h => many_passes hε (hN p s hs h)

/-- The space bound for algorithms that work on all simple graphs. -/
theorem space_general {p : ℕ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (ε : ℝ) (s : ℕ), ε ≤ 1 / (64 * (p:ℝ)^2) →
      GeneralPossible p N s ε (2/3) → spaceBound c p N ≤ s := by
  obtain ⟨c, hc, bound⟩ := space_online hp
  refine ⟨c, hc, ?_⟩
  filter_upwards [bound] with N hN ε s hε a
  exact hN ε s hε (tape_to_online (general_to_tape a))

/-- The pass bound for algorithms that work on all simple graphs. -/
theorem passes_general {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1/3) (K : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p s : ℕ, (s:ℝ) ≤ K * N * (Real.log N)^a →
      GeneralPossible p N s ε (2/3) → 1 / (8 * Real.sqrt ε) < p := by
  filter_upwards [pass_lower_bound hε hsmall (by norm_num : (0:ℝ) < 2/3) K a] with N hN
  exact fun p s hs h => many_passes hε (hN p s hs (general_to_tape h))

end Matching
