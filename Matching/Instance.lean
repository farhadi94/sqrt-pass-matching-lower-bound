import Matching.Flow
import Matching.GraphValid
import Matching.PortsConstruction
import Matching.Sizes

/-!
# Building the hard family, with exact counts

Each bundle carries the graph invariant and the communication inequality.
All copies use the same initial row. The product type of the tables gives
distinct coordinates to independent entries in different copies.
-/

namespace Matching
open Graph Sizes
open scoped Classical
noncomputable section

/-- A network with s levels and at least d rows per suffix at each level. -/
structure Bundle (Z : Type) [Fintype Z] (s d : ℕ) (z : ℝ) where
  I : Type
  A : Type
  T : Type
  P : Type
  V : Type
  B : Type
  [fi : Fintype I]
  [fa : Fintype A]
  [ft : Fintype T]
  [fp : Fintype P]
  [fv : Fintype V]
  [fb : Fintype B]
  [ni : Nonempty I]
  [na : Nonempty A]
  [nt : Nonempty T]
  net : Network I A Z T P V B
  valid : net.Valid s
  bound : Flow.Bound net s d
  active_count : (Fintype.card B : ℝ) = Fintype.card A * live (Fintype.card Z) z s
  node_count : (Fintype.card (Node P V) : ℝ) = Fintype.card A * nodes (Fintype.card Z) z s

attribute [instance] Bundle.fi Bundle.fa Bundle.ft Bundle.fp Bundle.fv Bundle.fb
  Bundle.ni Bundle.na Bundle.nt

namespace Bundle
variable {Z : Type} [Fintype Z] {p s d : ℕ} {z : ℝ}

abbrev Vertices (b : Bundle Z s d z) := Side b.P b.V b.B

theorem side_count (b : Bundle Z s d z) :
    (Fintype.card b.Vertices : ℝ) = Fintype.card b.A * cost (Fintype.card Z) z s := by
  have h := Fintype.card_le_of_injective _ (b.net.enter_inj (Classical.choice b.ni))
  have hx : Fintype.card b.Vertices + Fintype.card b.B = Fintype.card (Node b.P b.V) := by
    simp only [Vertices, Side, Leaf, Node, Fintype.card_sum, Fintype.card_fin]
    omega
  have hre := congrArg (Nat.cast : ℕ → ℝ) hx
  rw [Nat.cast_add, b.node_count, b.active_count] at hre
  rw [cost, mul_sub]
  linarith

section make
variable {Y I D P : Type} [Fintype Y] [Nonempty Y] [Fintype I] [Nonempty I]
    [Fintype D] [Fintype P]

def base [AddGroup Z] (h : Ports 1 I D Y P) (hd : 0 < d) (ht : d ≤ Fintype.card I)
    (ha : Fintype.card D * live (Fintype.card Z) z 0 =
      Fintype.card Y * live (Fintype.card Z) z 1)
    (hp : Fintype.card P = portBands 1 * Fintype.card Y) :
    Bundle Z 1 d z where
  I := I
  A := Y
  T := Y → I → Z
  P := P × Z
  V := Empty
  B := D × Z
  net := bottom Z h
  valid := bottom_valid Z h
  bound := Flow.bound_bottom h hd ht
  active_count := by rw [Fintype.card_prod, Nat.cast_mul]; exact ha
  node_count := by
    simp only [Node, Fintype.card_sum, Fintype.card_prod, Fintype.card_empty,
      hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, nodes, live]
    ring

def extend (h : Ports (s+1) I D Y P) (b : Bundle Z s d z)
    (hs : 0 < s) (hd : 0 < d) (ht : Fintype.card b.A * d ≤ Fintype.card I)
    (ha : Fintype.card D * live (Fintype.card Z) z s =
      Fintype.card Y * live (Fintype.card Z) z (s+1))
    (hp : Fintype.card P = portBands (s+1) * Fintype.card Y) :
    Bundle Z (s+1) d z where
  I := I
  A := Y × b.A
  T := (Y → I → b.I) × (Y → b.T)
  P := P × b.B
  V := Interior Y b.P b.V
  B := D × b.B
  net := Graph.step h b.net
  valid := step_valid h (by omega) b.valid
  bound := Flow.bound_step h b.net hd ht b.bound
  active_count := by
    simp only [Fintype.card_prod, Nat.cast_mul, b.active_count]
    calc
      _ = Fintype.card b.A * (Fintype.card D * live (Fintype.card Z) z s) := by ring
      _ = _ := by rw [ha]; ring
  node_count := by
    change (Fintype.card (((P × b.B) ⊕ Y × Node b.P b.V) ⊕ (P × b.B)) : ℝ) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, hp]
    push_cast
    rw [b.node_count, b.active_count, nodes]
    ring
end make
end Bundle

/-- The number u s bounds the number of complete addresses in a subtree
with s levels before replication. -/
def Budget (p g d : ℕ) (k u : ℕ → ℕ) : Prop :=
  u 0 = 1 ∧ ∀ s, 1 ≤ s → s ≤ p → 0 < k s ∧
    u (s-1) * (portBound p g * k s) ^ (portBound p g * k s) ≤ u s ∧
    u (s-1) * d ≤ 2 ^ (k s)

section replicate

private theorem more_live {s g m a r : ℕ} (hg : 2 < g) (q : ℝ)
    (ha : (2 * (s+1) * g) * a = ((g-2)*portBands (s+1))*m) :
    Fintype.card (Fin r × Fin a) * live q (density g) s =
      Fintype.card (Fin r × Fin m) * live q (density g) (s+1) := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [mul_assoc, mul_assoc, live_step hg q ha]

private theorem more_ports (s m r : ℕ) :
    Fintype.card (Fin r × Fin (portBands s * m)) =
    portBands s * Fintype.card (Fin r × Fin m) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Build every required number of disjoint root copies from the same
base dimensions. The first-level row alphabet is unchanged. -/
theorem bundles (Z : Type) [Fintype Z] [AddGroup Z] {p g d : ℕ}
    {k u : ℕ → ℕ} (hg : 2 < g) (hd : 0 < d) (budget : Budget p g d k u)
    (s : ℕ) (hs : 1 ≤ s) (hsp : s ≤ p) :
    ∃ m : ℕ, 0 < m ∧ m ≤ u s ∧ ∀ r : ℕ, 0 < r →
      ∃ b : Bundle Z s d (density g), Fintype.card b.I = 2 ^ (k s) ∧
        Fintype.card b.A = r * m := by
  induction s with
  | zero => omega
  | succ s ih =>
    obtain ⟨hk, hsize, hrow⟩ := budget.2 (s+1) hs hsp
    rw [Nat.add_sub_cancel] at hsize hrow
    obtain ⟨m, a, hm, _, hdim, ha, ⟨host⟩⟩ :=
      exists_ports_flats (p := p) hs hsp hg hk
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero (2 ^ k (s+1)) := ⟨by positivity⟩
    by_cases hzero : s = 0
    · subst s
      rw [budget.1, one_mul] at hsize hrow
      refine ⟨m, hm, hdim.trans hsize, ?_⟩
      intro r hr
      have : NeZero r := ⟨hr.ne'⟩
      have ht : d ≤ Fintype.card (Fin (2^k 1)) := by simpa using hrow
      let b : Bundle Z 1 d (density g) := Bundle.base (host.copies (Fin r)) hd ht
        (more_live hg _ ha) (more_ports 1 m r)
      exact ⟨b, Fintype.card_fin _, by change Fintype.card (Fin r × Fin m) = _; simp⟩
    · obtain ⟨j, hj, hu, recs⟩ := ih (by omega) (by omega)
      obtain ⟨child, _, hjc⟩ := recs 1 (by decide)
      rw [one_mul] at hjc
      have space : m * j ≤ u (s+1) := by
        rw [Nat.mul_comm]
        exact le_trans (Nat.mul_le_mul hu hdim) hsize
      refine ⟨m * j, Nat.mul_pos hm hj, space, ?_⟩
      intro r hr
      have : NeZero r := ⟨hr.ne'⟩
      have ht : Fintype.card child.A * d ≤ Fintype.card (Fin (2 ^ k (s+1))) := by
        rw [hjc, Fintype.card_fin]
        exact (Nat.mul_le_mul_right d hu).trans hrow
      let b := Bundle.extend (host.copies (Fin r)) child (by omega) hd ht
        (more_live hg _ ha) (more_ports _ m r)
      refine ⟨b, Fintype.card_fin _, ?_⟩
      change Fintype.card ((Fin r × Fin m) × child.A) = _
      simp [hjc, Nat.mul_assoc]

end replicate
end
end Matching
