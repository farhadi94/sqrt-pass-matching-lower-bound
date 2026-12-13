import Matching.Simulation
import Matching.Dimensions
import Matching.Conclude

/-!
# Space lower bound at every sufficiently large side size

The guard, alphabet and dimension schedule are chosen from the numerical
hypotheses. No host, distribution, or communication lower bound is an
extra hypothesis of the final theorem.
-/

namespace Matching
open Graph Sizes Filter
open scoped Classical
noncomputable section

theorem choose_copies {m n : ℕ} {C : ℝ} (hm : 0 < m) (hc : 0 < C)
    (h : (m:ℝ)*C ≤ n) :
    ∃ r : ℕ, 0 < r ∧ ((r*m:ℕ):ℝ)*C ≤ n ∧ (n:ℝ) < ((r*m:ℕ):ℝ)*C + (m:ℝ)*C := by
  have hmC : 0 < (m:ℝ)*C := by positivity
  let r := ⌊(n:ℝ) / ((m:ℝ)*C)⌋₊
  have hr : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hmC, one_mul]; exact h)
  have hlo : (r:ℝ) ≤ (n:ℝ) / ((m:ℝ)*C) := Nat.floor_le (by positivity)
  have hhi : (n:ℝ) / ((m:ℝ)*C) < r + 1 := Nat.lt_floor_add_one _
  refine ⟨r, hr, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (le_div_iff₀ hmC).mp hlo
  · simpa only [Nat.cast_mul, add_mul, one_mul, mul_assoc] using
      (div_lt_iff₀ hmC).mp hhi

/-- The hard network is scaled to fill the target number of vertices on
each side. Only the final partial copy is lost. -/
private theorem fit {p d g q n : ℕ} [NeZero q] {k u : ℕ → ℕ}
    (hp : 0 < p) (hg : 2 < g) (hd : 0 < d)
    (hb : Budget p g d k u) (hu : u p ^ 2 ≤ n) (hk : 2 ^ k p ≤ n)
    (hc : 0 < cost q (density g) p)
    (hmC : ∀ m : ℕ, m ^ 2 ≤ n → (m:ℝ) * cost q (density g) p ≤ n) :
    ∃ (b : Bundle (ZMod q) p d (density g)) (m : ℕ),
      m ^ 2 ≤ n ∧ Fintype.card b.I ≤ 2^n ∧
      Fintype.card b.Vertices ≤ n ∧
      (n:ℝ) < Fintype.card b.A * cost q (density g) p + m * cost q (density g) p := by
  obtain ⟨m, hm, hm', build⟩ := bundles (ZMod q) hg hd hb p hp le_rfl
  have hsq := (Nat.pow_le_pow_left hm' 2).trans hu
  obtain ⟨r, hr, hfit, hleft⟩ := choose_copies hm hc (hmC m hsq)
  obtain ⟨b, hi, ha⟩ := build r hr
  refine ⟨b, m, hsq, ?_, ?_, ?_⟩
  · rw [hi]
    exact hk.trans (Nat.lt_two_pow_self (n := n)).le
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [b.side_count, ha, ZMod.card]
    exact hfit
  · rwa [ha]

theorem choose_alphabet {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q : ℕ, 0 < q ∧ 1/(q:ℝ) < ρ := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ρ)
  have hq' : 0 < (q:ℝ) := lt_trans (by positivity) hq
  refine ⟨q, Nat.cast_pos.mp hq', ?_⟩
  rw [div_lt_iff₀ hq', mul_comm]
  exact (div_lt_iff₀ hρ).mp hq

/-- The quantitative space theorem for algorithms with a finite random
program and state-dependent final output. Here n is the number per side. -/
theorem machine_space_bound {p : ℕ} {ε ρ : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (hρ : 0 < ρ) (hgap : ε * (4 * (p:ℝ) ^ 2 - 1) < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, Possible p n s ε ρ →
        (n:ℝ) * Real.exp (c * rate p n) ≤ s := by
  obtain ⟨q, hq, hr⟩ := choose_alphabet hρ
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨g, hg, hC, hR, hCR⟩ :=
    choose_guard hp (Nat.cast_pos.mpr hq) hgap
  obtain ⟨c, hc, sched⟩ := exists_dimensions hp
    (portBound_pos (g := g) hp (by omega))
  obtain ⟨b, hb, finish⟩ := conclude p q _ _ ε ρ c hp hq hC hR hε hCR hr hc
  refine ⟨b, hb, ?_⟩
  filter_upwards [sched, eventual_small _ hC, finish] with n hn hsm hfin
  intro s alg
  obtain ⟨d, k, u, hd, hd', hu0, hu, hk, hrest⟩ := hn
  have budget : Budget p g d k u := ⟨hu0, hrest⟩
  obtain ⟨G, m, hsq, hi, hsize, hleft⟩ := fit hp hg hd budget hu hk hC hsm
  let embed : G.Vertices ↪ Fin n :=
    (Fintype.equivFin G.Vertices).toEmbedding.trans (Fin.castLEEmb hsize)
  have hcomm := G.finite_bound hp hi alg embed
  have hfit : (Fintype.card G.Vertices : ℝ) ≤ n := by exact_mod_cast hsize
  rw [G.side_count, ZMod.card] at hfit
  have hact := G.active_count
  rw [ZMod.card] at hact
  unfold Bundle.goalCount Flow.coeff at hcomm
  rw [ZMod.card] at hcomm
  exact hfin s d (Fintype.card G.A) m (Fintype.card G.B)
    hsq hd' hfit hleft hact hcomm

end
end Matching
