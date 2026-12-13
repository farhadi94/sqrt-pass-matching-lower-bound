import Std

/-!
# A deterministic simulation and its transcript cuts

Players are numbered from zero. A pass processes p, ..., 0. Cut j is just
after j has written in round j. Cut (p+1) includes the final block of
the final round. This file proves both the required silence and the
rectangle property directly for the state sequence of a machine.
-/

namespace Matching.Schedule

def round (p : Nat) : List Nat := (List.range (p+1)).reverse

def runs (p r : Nat) : List Nat := (List.replicate r (round p)).flatten

def before (p j : Nat) : List Nat :=
  runs p (j-1) ++ (List.range' j (p+1-j)).reverse

def gap (p j : Nat) : List Nat :=
  (List.range j).reverse ++ (List.range' (j+1) (p-j)).reverse

theorem final_cut (p : Nat) : before p (p+1) = runs p p := by
  simp [before]

theorem first_silent (p : Nat) : 0 ∉ before p 1 := by
  simp [before, runs, List.mem_range']
  omega

theorem stays_silent (p j : Nat) : j ∉ gap p j := by
  simp [gap, List.mem_range']
  omega

theorem round_split {p j : Nat} (h : j ≤ p+1) :
    round p = (List.range' j (p+1-j)).reverse ++ (List.range j).reverse := by
  have H := List.range'_append_1 (s := 0) (m := j) (n := p+1-j)
  rw [Nat.zero_add, Nat.add_sub_of_le h] at H
  unfold round
  rw [List.range_eq_range', ← H, List.reverse_append, List.range_eq_range']

theorem next_cut {p j : Nat} (hj : 1 ≤ j) (hp : j ≤ p) :
    before p (j+1) = before p j ++ gap p j := by
  have run : runs p j = runs p (j-1) ++ round p := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    unfold runs
    rw [List.replicate_succ']
    simp
  unfold before gap
  rw [Nat.add_sub_cancel, Nat.add_sub_add_right, run, round_split (j := j) (by omega)]
  simp [List.append_assoc]

theorem runs_length (p r : Nat) : (runs p r).length = r * (p+1) := by
  induction r with
  | zero => simp [runs]
  | succ r ih =>
    unfold runs at *
    rw [List.replicate_succ']
    simp [Nat.succ_mul, round] at *

def cap (p : Nat) := (p+1)*(p+1)+1

theorem cut_length {p j : Nat} (h : j ≤ p+1) :
    (before p j).length < cap p := by
  have hm := Nat.mul_le_mul_right (p+1) (show j - 1 ≤ p by omega)
  simp only [before, List.length_append, List.length_reverse, List.length_range',
    runs_length, cap, Nat.succ_mul]
  omega

variable {Ω σ I : Type}

/-- The trace includes the initial state and each state after a block. -/
def trace (f : Nat → σ → σ) (s : σ) : List Nat → List σ
  | [] => [s]
  | i :: r => s :: trace f (f i s) r

@[simp] theorem trace_length (f : Nat → σ → σ) (s : σ) (l : List Nat) :
    (trace f s l).length = l.length + 1 := by
  induction l generalizing s <;> simp [trace, *]

@[simp] theorem trace_head (f : Nat → σ → σ) (s : σ) (l : List Nat) :
    (trace f s l)[0]? = some s := by
  cases l <;> rfl

theorem trace_last (f : Nat → σ → σ) (s : σ) (l : List Nat) :
    (trace f s l)[l.length]? = some (l.foldl (fun a i => f i a) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simpa [trace] using ih (f i s)

theorem trace_mix {f g h : Nat → σ → σ} (s : σ) (l : List Nat)
    (he : trace f s l = trace g s l)
    (mix : ∀ i, h i = f i ∨ h i = g i) :
    trace h s l = trace f s l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [trace, List.cons.injEq, true_and] at he ⊢
    have eq : f i s = g i s := by
      exact Option.some.inj ((trace_head f _ l).symm.trans ((congrArg (fun x : List σ => x[0]?) he).trans (trace_head g _ l)))
    have : h i s = f i s := by
      rcases mix i with a | a <;> simp [a, eq]
    rw [this]
    rw [← eq] at he
    exact ih _ he

theorem trace_congr {f g : Nat → σ → σ} (s : σ) (l : List Nat)
    (h : ∀ i ∈ l, f i = g i) : trace f s l = trace g s l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    simp only [trace, h.1, ih _ h.2]

theorem trace_extend {f g : Nat → σ → σ} (s : σ) (l r : List Nat)
    (he : trace f s l = trace g s l) (tail : ∀ i ∈ r, f i = g i) :
    trace f s (l ++ r) = trace g s (l ++ r) := by
  induction l generalizing s with
  | nil => exact trace_congr s _ tail
  | cons i l ih =>
    simp only [List.cons_append, trace, List.cons.injEq, true_and] at he ⊢
    have eq : f i s = g i s := by
      exact Option.some.inj ((trace_head f _ l).symm.trans ((congrArg (fun x : List σ => x[0]?) he).trans (trace_head g _ l)))
    rw [← eq] at he ⊢
    exact ih _ he

/-- State sequences are padded with the initial state. The final transcript
also carries the root row, used to reconstruct the reference matching. -/
abbrev View (p : Nat) (σ I : Type) := (Fin (cap p) → σ) × I

def view (p : Nat) (act : Ω → Nat → σ → σ) (root : Ω → I)
    (s : σ) (base : I) (j : Nat) (x : Ω) : View p σ I :=
  (fun n => ((trace (act x) s (before p j))[n.val]?).getD s,
   if j = p+1 then root x else base)

theorem view_eq {p j : Nat} {act : Ω → Nat → σ → σ} {root : Ω → I}
    {s : σ} {base : I} {x y : Ω} (hj : j ≤ p+1)
    (h : view p act root s base j x = view p act root s base j y) :
    trace (act x) s (before p j) = trace (act y) s (before p j) := by
  apply List.ext_getElem (by simp)
  intro i hx hy
  have hi : i < cap p := by
    rw [trace_length] at hx
    have := cut_length hj
    omega
  have hh := congrFun (congrArg Prod.fst h) ⟨i, hi⟩
  simp only [view, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
    Option.getD_some] at hh
  exact hh

section
variable (p : Nat) (act : Ω → Nat → σ → σ) (root : Ω → I) (s : σ) (base : I)

theorem root_silent (hp : 0 < p) {x z : Ω}
    (hoff : ∀ i, i ≠ 0 → act z i = act x i) :
    view p act root s base 1 z = view p act root s base 1 x := by
  have eq := trace_congr (f := act z) (g := act x) s (before p 1) fun i hi =>
    hoff i (fun he => first_silent p (he ▸ hi))
  simp [view, eq, Nat.ne_of_gt hp]

theorem swap_preserves {j : Nat} (hj : 1 ≤ j) (hjp : j ≤ p) {x y z : Ω}
    (hr : root z = root x) (hon : act z j = act y j)
    (hoff : ∀ i, i ≠ j → act z i = act x i)
    (h : view p act root s base j x = view p act root s base j y) :
    view p act root s base j z = view p act root s base j x ∧
    view p act root s base (j+1) z = view p act root s base (j+1) x := by
  have H := trace_mix (h := act z) s _ (view_eq (by omega) h) (fun i => by
    by_cases e : i = j
    · exact .inr (e ▸ hon)
    · exact .inl (hoff i e))
  have K := trace_extend s _ (gap p j) H (fun i hi =>
    hoff i fun he => stays_silent p j (he ▸ hi))
  rw [← next_cut hj hjp] at K
  simp only [view, hr, H, K, and_self]

def finish (T : View p σ I) : σ × I :=
  (T.1 ⟨p*(p+1), by unfold cap; rw [Nat.succ_mul]; omega⟩, T.2)

theorem finish_eq (x : Ω) :
    finish p (view p act root s base (p+1) x) =
    ((runs p p).foldl (fun a i => act x i a) s, root x) := by
  have H := trace_last (act x) s (runs p p)
  rw [runs_length] at H
  simp [finish, view, final_cut, H]

end

end Matching.Schedule
