import Matching.Ports
import Matching.PortsPacking
import Mathlib.Data.ZMod.Basic

/-!
# The two checks on a finite torus

The active domain is indexed without using a filter. A band index, an
offset within the guarded part of that band, and all but one coordinate
give exactly one child label. This exhibits equal cardinalities and
makes the injectivity argument explicit.
-/

namespace Matching

/-- At the last level only band zero is used. Higher levels use bands
2 through 2s − 1. -/
def portBands (s : ℕ) : ℕ := if s = 1 then 1 else 2 * (s - 1)

theorem portBands_pos {s : ℕ} (hs : 0 < s) : 0 < portBands s := by
  unfold portBands
  split <;> omega

namespace PortConstruction

def band {s : ℕ} (h : Fin (portBands s)) : ℕ := if s = 1 then 0 else h.val + 2

theorem band_lt {s : ℕ} (h : Fin (portBands s)) : band h < 2 * s := by
  have := h.isLt
  unfold portBands at this
  unfold band
  split <;> split_ifs at this <;> omega

theorem band_ge {s : ℕ} (hs : s ≠ 1) (h : Fin (portBands s)) : 2 ≤ band h := by
  simp [band, hs]

theorem band_inj {s : ℕ} : Function.Injective (band (s := s)) := by
  intro i j hij
  by_cases hs : s = 1
  · subst s
    exact Subsingleton.elim (α := Fin 1) i j
  · apply Fin.ext
    simpa [band, hs] using hij

/-- The selected offset in the guarded part of band h, as an integer. -/
def slot (d l h z : ℕ) : ℤ := (h : ℤ) * d + l + z

/-- No wraparound occurs if we undo any translation of size at most l.
The quotient by d reads out the band number. -/
theorem readSlot {s d q h l : ℕ} (hh : h < 2 * s) (hd : d = q + 2 * l)
    (z : Fin q) {e : ℤ} (he : |e| ≤ (l : ℤ)) :
    let x : ZMod (2 * s * d) := ((slot d l h z.val - e : ℤ) : ZMod (2 * s * d))
    x.val / d = h ∧ (x.val : ℤ) = slot d l h z.val - e := by
  have hz := z.isLt
  have hs : 0 < s := by omega
  have hd' : 0 < d := by omega
  have : NeZero (2 * s * d) := ⟨by positivity⟩
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  let t := slot d l h z.val - e
  have ht₁ : ((h * d : ℕ) : ℤ) ≤ t := by
    unfold t slot
    push_cast
    omega
  have ht₂ : t < (((h + 1) * d : ℕ) : ℤ) := by
    unfold t slot
    rw [add_mul, one_mul]
    push_cast
    omega
  have hv : (((t : ZMod (2 * s * d)).val : ℕ) : ℤ) = t := by
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (le_trans (by positivity) ht₁)
      (lt_of_lt_of_le ht₂ (Int.ofNat_le.mpr (Nat.mul_le_mul_right d hh)))
  refine ⟨Nat.div_eq_of_lt_le ?_ ?_, hv⟩
  · exact Int.ofNat_le.mp (ht₁.trans_eq hv.symm)
  · exact Int.ofNat_lt.mp (hv.trans_lt ht₂)

theorem readSlot_zero {s d q h l : ℕ} (hh : h < 2 * s) (hd : d = q + 2 * l)
    (z : Fin q) :
    let x : ZMod (2 * s * d) := (slot d l h z.val : ZMod (2 * s * d))
    x.val / d = h ∧ (x.val : ℤ) = slot d l h z.val := by
  simpa only [sub_zero] using readSlot hh hd z (e := 0) (by simp)

def score {d M : ℕ} (v : Word d) (y : Fin d → ZMod M) : ZMod M :=
  ∑ i, (sign (v i) : ZMod M) * y i

def shift {d M : ℕ} (v : Word d) (t : ℤ) (y : Fin d → ZMod M) : Fin d → ZMod M :=
  y + fun i => (t : ZMod M) * sign (v i)

theorem score_shift {d M : ℕ} (v w : Word d) (t : ℤ) (y : Fin d → ZMod M) :
    score v (shift w t y) = score v y + ((t * cross v w : ℤ) : ZMod M) := by
  simp only [score, shift, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    cross, Int.cast_mul, Int.cast_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

abbrev Label (s d : ℕ) := Fin d → ZMod (2 * s * d)
abbrev Endpoint (s d : ℕ) := Fin (portBands s) × Label s d
abbrev Index (s r q : ℕ) :=
  Fin (portBands s) × Fin q × (Fin r → ZMod (2 * s * (r + 1)))

section Geometry
variable {s r q : ℕ}

/-- The first coordinate uniquely realizes the requested score since its
coefficient is a sign. The other r coordinates are free. -/
def chosen (v : Word (r + 1)) (l : ℕ) (a : Index s r q) : Label s (r + 1) :=
  Fin.cons
    ((sign (v 0) : ZMod (2 * s * (r + 1))) *
      ((slot (r+1) l (band a.1) a.2.1.val : ZMod (2 * s * (r + 1))) -
        ∑ i : Fin r, (sign (v i.succ) : ZMod (2 * s * (r + 1))) * a.2.2 i))
    a.2.2

theorem score_chosen (v : Word (r + 1)) (l : ℕ) (a : Index s r q) :
    score v (chosen v l a) = (slot (r+1) l (band a.1) a.2.1.val : ZMod (2 * s * (r + 1))) := by
  unfold score chosen
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  cases hi : v 0 <;> simp [sign]

/-- A row translates the child to band b while recording the source band. -/
def endpoint (v : Word (r + 1)) (l b : ℕ) (a : Index s r q) : Endpoint s (r + 1) :=
  (a.1, shift v ((b : ℤ) - band a.1) (chosen v l a))

theorem score_endpoint (v : Word (r + 1)) (l b : ℕ) (a : Index s r q) :
    score v (endpoint v l b a).2 =
      (slot (r+1) l b a.2.1.val : ZMod (2 * s * (r + 1))) := by
  unfold endpoint
  rw [score_shift, score_chosen, cross_self, ← Int.cast_add]
  congr 1
  unfold slot
  ring

variable {l : ℕ}

theorem chosen_band (hd : r + 1 = q + 2 * l) (v : Word (r + 1)) (a : Index s r q) :
    (score v (chosen v l a)).val / (r + 1) = band a.1 := by
  rw [score_chosen]
  exact (readSlot_zero (band_lt a.1) hd a.2.1).1

theorem chosen_inj (hd : r + 1 = q + 2 * l) (v : Word (r + 1)) :
    Function.Injective (chosen (s := s) (q := q) v l) := by
  intro a b h
  have hb : a.1 = b.1 := by
    apply band_inj
    rw [← chosen_band hd v a, ← chosen_band hd v b, h]
  have hz : a.2.1 = b.2.1 := by
    have he := congrArg (score v) h
    rw [score_chosen, score_chosen] at he
    have h₁ := (readSlot_zero (band_lt a.1) hd a.2.1).2
    have h₂ := (readSlot_zero (band_lt b.1) hd b.2.1).2
    rw [he, h₂, hb] at h₁
    apply Fin.ext
    unfold slot at h₁
    omega
  refine Prod.ext hb (Prod.ext hz ?_)
  funext i
  simpa only [chosen, Fin.cons_succ] using congrFun h i.succ

theorem endpoint_inj (hd : r + 1 = q + 2 * l) (v : Word (r + 1)) (b : ℕ) :
    Function.Injective (endpoint (s := s) (q := q) v l b) := by
  intro a c h
  have he := congrArg Prod.snd h
  have hb : a.1 = c.1 := congrArg (@Prod.fst _ (Label s (r+1))) h
  simp only [endpoint, shift] at he
  rw [hb] at he
  exact chosen_inj hd v (add_right_cancel he)

theorem endpoint_band (hd : r + 1 = q + 2 * l) {b : ℕ} (hb : b < 2 * s)
    (v : Word (r + 1)) (a : Index s r q) :
    (score v (endpoint v l b a).2).val / (r + 1) = b := by
  rw [score_endpoint]
  exact (readSlot_zero hb hd a.2.1).1

/-- If a port of another row coincides with an active port of the intended
row, the original child was already in the tested band of the intended row. -/
theorem wrong_row (hd : r + 1 = q + 2 * l) {b : ℕ} (hb : b < 2 * s)
    {v w : Word (r + 1)} (hc : 2 * (s : ℤ) * |cross v w| < (l : ℤ))
    {a c : Index s r q} (he : endpoint w l b c = endpoint v l b a) :
    (score v (chosen w l c)).val / (r + 1) = b := by
  let e := ((b : ℤ) - band c.1) * cross v w
  have ht : |(b : ℤ) - band c.1| ≤ 2 * (s : ℤ) := by
    have := band_lt c.1
    rw [abs_le]
    omega
  have hsmall : |e| ≤ (l : ℤ) := by
    unfold e
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans hc.le
  have hshift : score v (chosen w l c) + (e : ZMod (2 * s * (r + 1))) =
      (slot (r+1) l b a.2.1.val : ZMod (2 * s * (r + 1))) := by
    rw [← score_endpoint v l b a, ← he]
    exact (score_shift v w _ _).symm
  rw [eq_sub_of_add_eq hshift, ← Int.cast_sub]
  exact (readSlot hb hd a.2.1 hsmall).1

theorem bottom_enter (v : Word (r + 1)) (l : ℕ) (a : Index 1 r q) :
    (endpoint v l 0 a).2 = chosen v l a := by
  simp [endpoint, band, shift]
  rfl

/-- Every packed family of signs supplies the required local port interface. -/
def torus {I : Type} (hs : 0 < s) (hd : r + 1 = q + 2 * l)
    (v : I → Word (r + 1))
    (hc : ∀ i j, i ≠ j → 2 * (s : ℤ) * |cross (v i) (v j)| < (l : ℤ)) :
    Ports s I (Index s r q) (Label s (r + 1)) (Endpoint s (r + 1)) where
  child i := chosen (v i) l
  enter i := endpoint (v i) l 0
  exit i := endpoint (v i) l 1
  child_inj i := chosen_inj hd (v i)
  enter_inj i := endpoint_inj hd (v i) 0
  exit_inj i := endpoint_inj hd (v i) 1
  disjoint i a c he := by
    have h := endpoint_band hd (show 0 < 2 * s by omega) (v i) a
    rw [he, endpoint_band hd (show 1 < 2 * s by omega)] at h
    omega
  check := by
    intro i j k a b c d hbot hy he hx
    have h₀ : 0 < 2 * s := by omega
    have h₁ : 1 < 2 * s := by omega
    by_cases hj : j = i
    · subst j
      refine ⟨rfl, ?_⟩
      by_contra hk
      have hw := wrong_row hd h₁ (hc _ _ (Ne.symm hk)) hx
      rw [← hy, chosen_band hd] at hw
      have := band_ge (fun h => hk (hbot h).symm) c.1
      omega
    · have hw := wrong_row hd h₀ (hc _ _ (Ne.symm hj)) he
      rw [hy] at hw
      by_cases hk : k = i
      · subst k
        rw [chosen_band hd] at hw
        have := band_ge (fun h => hj (hbot h)) d.1
        omega
      · rw [wrong_row hd h₁ (hc _ _ (Ne.symm hk)) hx] at hw
        omega
  bottom := by
    intro h i j a b he
    subst s
    simpa only [bottom_enter] using congrArg Prod.snd he
  bottom_rev := by
    intro h i j a b hy
    subst s
    apply Prod.ext
    · exact Subsingleton.elim (α := Fin 1) a.1 b.1
    · simpa only [bottom_enter] using hy

end Geometry
end PortConstruction
end Matching
