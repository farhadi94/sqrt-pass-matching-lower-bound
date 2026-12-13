import Matching.GraphBottom
import Matching.GraphDecoder
import Matching.GraphPacking

/-! # The recursive network invariant -/

namespace Matching.Graph
noncomputable section
open scoped Classical

variable {p s : ℕ} {I D Y P J A Z T W V B : Type}
  {g : Network J A Z T W V B}

private theorem common_node {a b : W ⊕ V} (h : src a = dst b) : a=b := by
  rcases a with x|v <;> rcases b with y|w <;> simp [src,dst] at h
  subst w
  rfl

theorem step_valid (H : Ports s I D Y P) (hs : s ≠ 1) (hc : g.Valid p) :
    (step H g).Valid (p+1) := by
  refine ⟨?_,?_,?_,?_,step_packed H g hc.packed,step_extracts H hs g hc.extracts⟩
  · rintro t (_|k) x y h he
    · rcases h with ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,rfl,rfl⟩ <;> cases he
    · obtain ⟨_,_,_,rfl,rfl,hw⟩ := h
      exact hc.off_diag hw (common_node (congrArg Prod.snd (Sum.inr.inj he)))
  · rintro t (_|j) (_|k) x y h h'
    · rfl
    · obtain ⟨_,_,_,rfl,rfl,_⟩ := h'
      rcases h with ⟨_,_,_,e,_⟩ | ⟨_,_,_,_,e⟩ <;> cases e
    · obtain ⟨_,_,_,rfl,rfl,_⟩ := h
      rcases h' with ⟨_,_,_,e,_⟩ | ⟨_,_,_,_,e⟩ <;> cases e
    · obtain ⟨u,a,b,rfl,rfl,hw⟩ := h
      obtain ⟨v,a',b',h1,h2,hw'⟩ := h'
      have hu : u = v := congrArg Prod.fst (Sum.inr.inj h1)
      have ha : a = a' := src_inj (congrArg Prod.snd (Sum.inr.inj h1))
      have hb : b = b' := dst_inj (congrArg Prod.snd (Sum.inr.inj h2))
      subst v a' b'
      exact congrArg Nat.succ (hc.owner hw hw')
  · rintro t (_|k) x y h
    · exact Nat.zero_lt_succ _
    · obtain ⟨_,_,_,_,_,hw⟩ := h
      exact Nat.succ_lt_succ (hc.bound hw)
  · rintro x x' a b ⟨v,rfl,hm⟩ ⟨v',rfl,hm'⟩
    rw [hc.mark_unique hm hm']

end
end Matching.Graph
