import Matching.Comm
import Matching.GraphConstruct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Composing the one-table communication argument

The full input and the address space are held fixed throughout the proof.
At an intermediate level, H is the type of earlier child labels. A product
equivalence isolates all the tables below that level. Two different
factorizations expose either its first row table or the forest below it.
-/

namespace Matching.Flow
open Graph Comm
open scoped Classical
noncomputable section

variable {Ω W U H R Y I K D P A Z T V B : Type}

def atLeaf (e : Ω ≃ (H → Y → I → Z) × R) : Ω ≃ ((H × Y) × I → Z) × R where
  toFun x := (fun v => (e x).1 v.1.1 v.1.2 v.2, (e x).2)
  invFun v := e.symm (fun h y i => v.1 ((h,y),i), v.2)
  left_inv x := e.symm_apply_apply x
  right_inv v := by simp

abbrev Tables (Y I K T : Type) := (Y → I → K) × (Y → T)

def atHead (e : Ω ≃ (H → Tables Y I K T) × R) :
    Ω ≃ ((H × Y) × I → K) × (H → Y → T) × R where
  toFun x := (fun v => ((e x).1 v.1.1).1 v.1.2 v.2, fun h => ((e x).1 h).2, (e x).2)
  invFun v := e.symm (fun h => (fun y i => v.1 ((h,y),i), v.2.1 h), v.2.2)
  left_inv x := e.symm_apply_apply x
  right_inv v := by simp

def below (e : Ω ≃ (H → Tables Y I K T) × R) :
    Ω ≃ (H × Y → T) × (H → Y → I → K) × R where
  toFun x := (fun v => ((e x).1 v.1).2 v.2, fun h => ((e x).1 h).1, (e x).2)
  invFun v := e.symm (fun h => (v.2.1 h, fun y => v.1 (h,y)), v.2.2)
  left_inv x := e.symm_apply_apply x
  right_inv v := by simp

def addr (a : W ≃ H × Y × A) : W ≃ (H × Y) × A :=
  a.trans (Equiv.prodAssoc H Y A).symm

theorem leaf_swap (e : Ω ≃ (H → Y → I → Z) × R) (x y : Ω) :
    e (swapIn (atLeaf e) x y) = ((e y).1, (e x).2) := by
  simp [swapIn, atLeaf]

theorem head_swap (e : Ω ≃ (H → Tables Y I K T) × R) (x y : Ω) :
    e (swapIn (atHead e) x y) =
      (fun h => (((e y).1 h).1, ((e x).1 h).2), (e x).2) := by
  simp [swapIn, atHead]

/-- A transcript cut is stable under replacing any one layer by the layer
from another input with the same prefix. The other coordinates, including
the root, are fixed. This is obtained from the actual state trace. -/
def Stable (g : Network I A Z T P V B) (p : ℕ)
    (e : Ω ≃ (H → T) × R) (cut : ℕ → Ω → U) : Prop :=
  ∀ (j : ℕ), j < p → ∀ x y z,
    (e z).2 = (e x).2 →
    (∀ h k, g.wire ((e z).1 h) k =
      g.wire (if k = j then (e y).1 h else (e x).1 h) k) →
    cut j x = cut j y →
    cut j z = cut j x ∧ cut (j+1) z = cut (j+1) x

def coeff (bits w d : ℕ) : ℝ := Real.sqrt ((bits : ℝ) / ((w : ℝ) * d))

/-- D is a uniform lower bound for the number of rows divided by the
number of suffixes *after* their level. -/
def Bound [Fintype I] [Fintype Z] (g : Network I A Z T P V B) (p d : ℕ) : Prop :=
  ∀ {Ω W U H R : Type}
    [Fintype Ω] [Nonempty Ω] [Fintype W] [Nonempty W]
    [Fintype U] [Nonempty U] [Fintype H] [Nonempty H]
    [Fintype R] [Nonempty R]
    (e : Ω ≃ (H → T) × R) (a : W ≃ H × A)
    (cut : ℕ → Ω → U) (J : Ω → W → I) (bits : ℕ) (δ : ℝ),
    Fintype.card U ≤ 2 ^ bits →
    Stable g p e cut →
    (∀ x y, (e x).2 = (e y).2 → ∀ w, J x w = J y w) →
    BiasLE (cut 0) J δ →
    BiasLE (cut p) (fun x w => g.look (J x w) ((e x).1 (a w).1) (a w).2)
      (δ + p * coeff bits (Fintype.card W) d)

theorem relax [Fintype Ω] [Fintype W] [Fintype I]
    {u : Ω → U} {J : Ω → W → I} {α β : ℝ}
    (h : BiasLE u J α) (hle : α ≤ β) : BiasLE u J β := by
  intro g hg
  exact (h g hg).trans (add_le_add_right hle _)

theorem cost_le {bits w d m t : ℕ} (hw : 0 < w) (hd : 0 < d)
    (h : w * d ≤ m * t) :
    Real.sqrt ((bits : ℝ) / ((m : ℝ) * t)) ≤ coeff bits w d := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact_mod_cast h


variable {p s d : ℕ}

theorem bound_bottom [Fintype Y] [Nonempty Y] [Fintype I] [Nonempty I]
    [Fintype Z] [AddGroup Z]
    (ports : Ports 1 I D Y P) (hd : 0 < d)
    (rows : d ≤ Fintype.card I) : Bound (bottom Z ports) 1 d := by
  intro Ω W U H R _ _ _ _ _ _ _ _ _ _ e a cut J bits δ hbits st rest prev
  have same (x y : Ω) (h : cut 0 x = cut 0 y) :
      cut 0 (swapIn (atLeaf e) x y) = cut 0 x ∧
      cut 1 (swapIn (atLeaf e) x y) = cut 1 x := by
    apply st 0 (by decide) x y _ _ _ h
    · rw [leaf_swap]
    · intro t k
      rw [leaf_swap]
      cases k with
      | zero => rfl
      | succ k => funext v w; simp [bottom]
  let he : W ≃ (H × Y) × Unit := a.trans (Equiv.prodPUnit (H × Y)).symm
  have hb := Comm.step (cut 0) (cut 1) J (fun x w => (e x).1 (a w).1 (a w).2 (J x w))
    (atLeaf e) he bits δ hbits (fun x y h => (same x y h).1)
    (fun x y h => (same x y h).2)
    (fun x y => rest _ _ (by rw [leaf_swap])) (fun _ _ => rfl) prev
  apply relax hb
  rw [Nat.cast_one, one_mul]
  exact add_le_add_right (cost_le Fintype.card_pos hd
    (by rw [Fintype.card_congr a]; exact Nat.mul_le_mul_left _ rows)) δ

theorem descend {N : Type} (ports : Ports s I D Y N) (g : Network K A Z T P V B)
    (e : Ω ≃ (H → Tables Y I K T) × R)
    (cut : ℕ → Ω → U) (st : Stable (Graph.step ports g) (p+1) e cut) :
    Stable g p (below e) (fun j => cut (j+1)) := by
  intro j hj x y z hold hw hcut
  have hpair : (fun h => ((e z).1 h).1, (e z).2) =
               (fun h => ((e x).1 h).1, (e x).2) := hold
  have hsnd := congrArg Prod.snd hpair
  apply st (j+1) (by omega) x y z hsnd _ hcut
  intro h k
  cases k with
  | zero =>
    have hf : ((e z).1 h).1 = ((e x).1 h).1 := congrFun (congrArg Prod.fst hpair) h
    funext v w
    simp [Graph.step, hf]
  | succ k =>
    have ht (y' : Y) : g.wire (((e z).1 h).2 y') k =
        g.wire ((if k = j then (e y).1 h else (e x).1 h).2 y') k := by
      simpa only [below, Equiv.coe_fn_mk, ite_apply, apply_ite Prod.snd] using hw (h,y') k
    funext v w
    simp only [Graph.step, Nat.succ.injEq, liftWire, ht]


theorem bound_step {N : Type} [Fintype Y] [Nonempty Y]
    [Fintype I] [Nonempty I] [Fintype K] [Nonempty K] [Fintype A] [Nonempty A]
    [Fintype T] [Nonempty T] [Fintype Z]
    (ports : Ports s I D Y N) (g : Network K A Z T P V B) (hd : 0 < d)
    (rows : Fintype.card A * d ≤ Fintype.card I) (child : Bound g p d) :
    Bound (Graph.step ports g) (p+1) d := by
  intro Ω W U H R _ _ _ _ _ _ _ _ _ _ e a cut J bits δ hbits st rest prev
  have same (x y : Ω) (h : cut 0 x = cut 0 y) :
      cut 0 (swapIn (atHead e) x y) = cut 0 x ∧
      cut 1 (swapIn (atHead e) x y) = cut 1 x := by
    apply st 0 (by omega) x y _ _ _ h
    · rw [head_swap]
    · intro t k
      rw [head_swap]
      cases k <;> rfl
  let pick : Ω → W → K := fun x w => ((e x).1 (a w).1).1 (a w).2.1 (J x w)
  have hb := Comm.step (cut 0) (cut 1) J pick (atHead e) (addr a) bits δ hbits
    (fun x y h => (same x y h).1) (fun x y h => (same x y h).2)
    (fun x y => rest _ _ (by rw [head_swap])) (fun _ _ => rfl) prev
  have mult : Fintype.card W * d ≤ Fintype.card (H × Y) * Fintype.card I := by
    rw [Fintype.card_congr (addr a), Fintype.card_prod, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ rows
  have prev' := relax hb (add_le_add_right (cost_le Fintype.card_pos hd mult) δ)
  have indep (x y : Ω) (he : (below e x).2 = (below e y).2) (w : W) : pick x w = pick y w := by
    have hpair : (fun h => ((e x).1 h).1, (e x).2) =
                 (fun h => ((e y).1 h).1, (e y).2) := he
    have heq := congrFun (congrArg Prod.fst hpair) (a w).1
    have hsnd := congrArg Prod.snd hpair
    dsimp only [pick] at *
    rw [rest _ _ hsnd, heq]
  have result := child (below e) (addr a) (fun j => cut (j+1))
    pick bits _ hbits (descend ports g e cut st) indep prev'
  rw [show δ + ((p+1 : ℕ) : ℝ) * coeff bits (Fintype.card W) d =
    δ + coeff bits (Fintype.card W) d + (p:ℝ) * coeff bits (Fintype.card W) d by
      push_cast; ring]
  exact result

end
end Matching.Flow
