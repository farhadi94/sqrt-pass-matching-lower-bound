import Matching.PortsGeometry

/-!
# Port counts and finite indexing

For fixed depth and guard parameter, k controls the row count 2^k.
At all levels s ≤ p the child-label space has size at most
(Ck)^(Ck), with C = 128 p³ g². The active fraction is exact.
-/

namespace Matching

/-- Changing the names of active indices, labels and endpoints preserves
all the local tests. -/
def Ports.relabel {s : ℕ} {I D D' Y Y' P P' : Type} (H : Ports s I D Y P)
    (d : D' ≃ D) (y : Y ≃ Y') (p : P ≃ P') : Ports s I D' Y' P' where
  child i a := y (H.child i (d a))
  enter i a := p (H.enter i (d a))
  exit i a := p (H.exit i (d a))
  child_inj i := y.injective.comp ((H.child_inj i).comp d.injective)
  enter_inj i := p.injective.comp ((H.enter_inj i).comp d.injective)
  exit_inj i := p.injective.comp ((H.exit_inj i).comp d.injective)
  disjoint _ _ _ h := H.disjoint _ _ _ (p.injective h)
  check h hy he hx := H.check h (y.injective hy) (p.injective he) (p.injective hx)
  bottom hs _ _ _ _ h := congrArg y (H.bottom hs (p.injective h))
  bottom_rev hs _ _ _ _ h := congrArg p (H.bottom_rev hs (y.injective h))

def portBound (p g : ℕ) : ℕ := 128 * p ^ 3 * g ^ 2

theorem portBound_pos {p g : ℕ} (hp : 0 < p) (hg : 0 < g) : 0 < portBound p g := by
  unfold portBound
  positivity

open PortConstruction

private theorem label_bound {s g k d p : ℕ} (hs : 0 < s) (hsp : s ≤ p)
    (hg : 0 < g) (hk : 0 < k) (hd : d = dimension s g k) :
    (2 * s * d) ^ d ≤ (portBound p g * k) ^ (portBound p g * k) := by
  have hp : 0 < p := hs.trans_le hsp
  have hbase : 2 * s * d ≤ portBound p g * k := by
    rw [hd]
    unfold dimension guardWidth portBound
    calc
      _ = 128 * s ^ 3 * g ^ 2 * k := by ring
      _ ≤ _ := Nat.mul_le_mul_right k (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsp _)))
  have hexp : d ≤ portBound p g * k :=
    (Nat.le_mul_of_pos_left d (show 0 < 2 * s by omega)).trans hbase
  exact (Nat.pow_le_pow_left hbase d).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (portBound_pos hp hg) hk) hexp)

/-- The row count is fixed across levels. At depth s the number of active
children per row is a, the number of possible children is m, and each
endpoint array has exactly portBands s times m positions. -/
theorem exists_ports_flats {s g k p : ℕ} (hs : 0 < s) (hsp : s ≤ p)
    (hg : 2 < g) (hk : 0 < k) :
    ∃ m a : ℕ, 0 < m ∧ 0 < a ∧ m ≤ (portBound p g * k) ^ (portBound p g * k) ∧
      (2 * s * g) * a = ((g - 2) * portBands s) * m ∧
      Nonempty (Ports s (Fin (2 ^ k)) (Fin a) (Fin m) (Fin (portBands s * m))) := by
  have hg' : 0 < g := by omega
  let l := guardWidth s g k
  let q := (g - 2) * l
  have hl : 0 < l := by unfold l guardWidth; positivity
  have hq : 0 < q := Nat.mul_pos (by omega) hl
  have hd : 0 < dimension s g k := Nat.mul_pos hg' hl
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hd' : r + 1 = g * l := hr.symm
  have hw : r + 1 = q + 2 * l := by
    calc
      _ = ((g - 2) + 2) * l := by rw [Nat.sub_add_cancel hg.le, hd']
      _ = _ := Nat.add_mul _ _ _
  let M := 2 * s * (r + 1)
  have hM : 0 < M := by unfold M; positivity
  have : NeZero (2 * s * (r + 1)) := ⟨hM.ne'⟩
  let m := M ^ (r + 1)
  let a := portBands s * (q * M ^ r)
  have hb := portBands_pos hs
  refine ⟨m, a, pow_pos hM _, by unfold a; positivity,
    label_bound hs hsp hg' hk hr.symm, ?_, ?_⟩
  · unfold a q m M
    rw [pow_succ, hd']
    ring
  · obtain ⟨v, hv⟩ := packing hs hg' hk hr.symm
    have hy : Fintype.card (Label s (r + 1)) = m := by
      simp only [Label, Fintype.card_fun, ZMod.card, Fintype.card_fin, m, M]
    have ha : Fintype.card (Index s r q) = a := by
      simp only [Index, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, a, M]
    have he : Fintype.card (Endpoint s (r + 1)) = portBands s * m := by
      rw [Fintype.card_prod, Fintype.card_fin, hy]
    exact ⟨(torus hs hw v hv).relabel (Fintype.equivFinOfCardEq ha).symm
      (Fintype.equivFinOfCardEq hy) (Fintype.equivFinOfCardEq he)⟩

end Matching
