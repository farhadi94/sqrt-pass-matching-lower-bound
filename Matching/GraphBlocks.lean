import Matching.Graph

/-! # Stream blocks are a disjoint partition of the graph -/

namespace Matching.Graph.Network
noncomputable section
open scoped Classical

variable {I A Z T P V B : Type} [Fintype P] [Fintype V] [Fintype B]
variable (g : Network I A Z T P V B)
variable {i : I} {t : T} {p k l : ℕ} {e : Side P V B × Side P V B}

theorem mem_block : e ∈ g.block i t k ↔ g.edgeAt i t k e.1 e.2 := by
  simp [block]

theorem mem_graph : e ∈ g.graph i t ↔ ∃ j, g.edgeAt i t j e.1 e.2 := by
  simp [graph]

theorem mem_block_graph (he : e ∈ g.block i t k) : e ∈ g.graph i t :=
  g.mem_graph.mpr ⟨k,g.mem_block.mp he⟩

theorem mem_fixed_graph (he : g.fixed i e.1 e.2) : e ∈ g.graph i t :=
  g.mem_graph.mpr ⟨0,he⟩

theorem mem_arc_graph {x y : P ⊕ V} (ha : g.arc t x y) :
    (.inl x,.inl y) ∈ g.graph i t := by
  obtain ⟨k,h⟩ := ha
  exact g.mem_graph.mpr ⟨k+1,x,y,rfl,rfl,h⟩

theorem obs_arc {Q : Finset (Side P V B × Side P V B)}
    (hs : Q ⊆ g.graph i t) {x y : P ⊕ V} (ho : observe Q x y) : g.arc t x y := by
  obtain ⟨_ | k,h⟩ := g.mem_graph.mp (hs ho.1)
  · change g.fixed i (.inl x) (.inl y) at h
    rcases h with ⟨v,hx,hy⟩ | ⟨a,_,h⟩ | ⟨a,h,_⟩
    · exact (ho.2 ((Sum.inl.inj hx).trans (Sum.inl.inj hy).symm)).elim
    · cases h
    · cases h
  · obtain ⟨a,b,ha,hb,h⟩ := h
    have ex : x = a := Sum.inl.inj ha
    have ey : y = b := Sum.inl.inj hb
    subst a b
    exact ⟨k,h⟩

variable {g}

theorem Valid.exists_block (h : g.Valid p) (he : e ∈ g.graph i t) :
    ∃ k ≤ p, e ∈ g.block i t k := by
  obtain ⟨_ | j,hj⟩ := g.mem_graph.mp he
  · exact ⟨0,Nat.zero_le _,g.mem_block.mpr hj⟩
  · refine ⟨j+1,?_,g.mem_block.mpr hj⟩
    obtain ⟨_,_,_,_,hw⟩ := hj
    exact h.bound hw

omit [Fintype V] in
private theorem Valid.no_overlap (h : g.Valid p) (h₀ : g.edgeAt i t 0 e.1 e.2)
    (hk : g.edgeAt i t (k+1) e.1 e.2) : False := by
  obtain ⟨x,y,hx,hy,hw⟩ := hk
  rw [hx,hy] at h₀
  change g.fixed i (.inl x) (.inl y) at h₀
  rcases h₀ with ⟨v,hx',hy'⟩ | ⟨a,_,he⟩ | ⟨a,he,_⟩
  · exact h.off_diag hw ((Sum.inl.inj hx').trans (Sum.inl.inj hy').symm)
  · cases he
  · cases he

theorem Valid.block_unique (h : g.Valid p)
    (he : e ∈ g.block i t k) (he' : e ∈ g.block i t l) : k=l := by
  have hk := g.mem_block.mp he
  have hl := g.mem_block.mp he'
  cases k <;> cases l
  · rfl
  · exact (h.no_overlap hk hl).elim
  · exact (h.no_overlap hl hk).elim
  · obtain ⟨x,y,hx,hy,hw⟩ := hk
    obtain ⟨x',y',hx',hy',hw'⟩ := hl
    have ex : x = x' := Sum.inl.inj (hx.symm.trans hx')
    have ey : y = y' := Sum.inl.inj (hy.symm.trans hy')
    subst x' y'
    exact congrArg Nat.succ (h.owner hw hw')

end
end Matching.Graph.Network
