import Matching.Flow
import Matching.Schedule
import Matching.CommAvg
import Mathlib.Data.Fintype.BigOperators

/-!
# The communication bound for actual block transitions

An arbitrary state machine consumes blocks. Block zero depends only on the
root row. Block j+1 can depend on every wire of level j but on no other
input. No limit is put on the computation of a transition.
-/

namespace Matching.Board
open Graph Schedule Flow Comm
open scoped Classical
noncomputable section

variable {I A Z T P V B σ : Type} {p d : ℕ}

/-- The precise locality needed of the state transitions. -/
structure Local (g : Network I A Z T P V B) (act : I × T → ℕ → σ → σ) : Prop where
  first : ∀ x y : I × T, x.1 = y.1 → act x 0 = act y 0
  next : ∀ (x y : I × T) (k : ℕ), g.wire x.2 k = g.wire y.2 k → act x (k+1) = act y (k+1)

def rootEquiv (I T : Type) : I × T ≃ (Unit → T) × I where
  toFun x := (fun _ => x.2, x.1)
  invFun x := (x.2, x.1 ())
  left_inv _ := rfl
  right_inv _ := rfl

def prefixCut (p : ℕ) (act : I × T → ℕ → σ → σ) (s : σ) (b : I)
    (j : ℕ) : I × T → View p σ I := view p act Prod.fst s b (j+1)

variable {g : Network I A Z T P V B} {act : I × T → ℕ → σ → σ}

theorem stable (loc : Local g act) (s : σ) (b : I) :
    Stable g p (rootEquiv I T) (prefixCut p act s b) := by
  intro j hj x y z hr hw h
  change z.1 = x.1 at hr
  have rel (k : ℕ) : g.wire z.2 k = g.wire (if k = j then y.2 else x.2) k := hw () k
  apply swap_preserves p act Prod.fst s b (j := j+1) (by omega) hj hr _ _ h
  · exact loc.next _ _ _ (by simpa using rel j)
  · intro k hk
    cases k with
    | zero => exact loc.first _ _ hr
    | succ k =>
      apply loc.next
      simpa [show k ≠ j by omega] using rel k

theorem init_bias [Fintype I] [Nonempty I] [Fintype T] [Fintype A]
    (loc : Local g act) (hp : 0 < p) (s : σ) (b : I) :
    BiasLE (prefixCut p act s b 0) (fun x (_ : A) => x.1) 0 := by
  have h : prefixCut p act s b 0 =
      fun x : I × T => prefixCut p act s b 0 (b,x.2) := by
    funext x
    apply root_silent p act Prod.fst s b hp
    intro i hi
    cases i with
    | zero => contradiction
    | succ k => exact loc.next _ _ _ rfl
  intro f _
  rw [h, avg_prod, avg_prod, add_zero]
  simp only [avg_const]
  rw [avg_comm]
  apply le_of_eq
  apply avg_congr
  intro t
  exact avg_comm (fun (i : I) (w : A) => f (prefixCut p act s b 0 (b,t)) w i)

theorem size [Fintype I] [Fintype σ] {s r : ℕ}
    (hs : Fintype.card σ ≤ 2 ^ s) (hr : Fintype.card I ≤ 2 ^ r) :
    Fintype.card (View p σ I) ≤ 2 ^ (s * cap p + r) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hs _) hr

/-- The terminal state and the initial row can be read from the last cut. -/
theorem final [Fintype I] [Nonempty I] [Fintype T] [Nonempty T]
    [Fintype A] [Nonempty A] [Fintype Z] [Fintype σ] [Nonempty σ]
    (loc : Local g act) (bound : Bound g p d) (hp : 0 < p)
    (s : σ) (b : I) (bits : ℕ) (hc : Fintype.card (View p σ I) ≤ 2 ^ bits) :
    BiasLE (prefixCut p act s b p)
      (fun x w => g.look x.1 x.2 w)
      (p * coeff bits (Fintype.card A) d) := by
  have res := bound (rootEquiv I T) (Equiv.punitProd A).symm
    (prefixCut p act s b) (fun x _ => x.1) bits 0 hc (stable loc s b)
    (fun _ _ h _ => h) (init_bias loc hp s b)
  rw [zero_add] at res
  exact res

end
end Matching.Board
