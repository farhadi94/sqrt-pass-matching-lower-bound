import Std

/-!
# Local interfaces for the two checks on a child

An element of D numbers one active child of a row. Using a single type D for
all rows enforces equal sizes by construction. The full label in Y, rather
than this local number, identifies the recursive child. The two copies of
the same type P are used for the entrance and exit arrays.
-/

namespace Matching

structure Ports (s : Nat) (I D Y P : Type) where
  child : I → D → Y
  enter : I → D → P
  exit : I → D → P
  child_inj : ∀ i, Function.Injective (child i)
  enter_inj : ∀ i, Function.Injective (enter i)
  exit_inj : ∀ i, Function.Injective (exit i)
  disjoint : ∀ i a b, enter i a ≠ exit i b
  check : ∀ {i j k a b c d}, (s = 1 → j = k) →
    child j c = child k d → enter j c = enter i a → exit k d = exit i b →
    j = i ∧ k = i
  bottom : s = 1 → ∀ {i j a b}, enter i a = enter j b → child i a = child j b
  bottom_rev : s = 1 → ∀ {i j a b}, child i a = child j b → enter i a = enter j b

namespace Ports
variable {s : Nat} {I D Y P : Type} (H : Ports s I D Y P)

/-- When the two tests succeed, the two local numbers agree as well. -/
theorem check_full {i j k : I} {a b c d : D} (h : s = 1 → j = k)
    (hy : H.child j c = H.child k d) (hl : H.enter j c = H.enter i a)
    (hr : H.exit k d = H.exit i b) :
    j = i ∧ k = i ∧ c = a ∧ d = b ∧ a = b := by
  obtain ⟨rfl, rfl⟩ := H.check h hy hl hr
  obtain rfl := H.enter_inj _ hl
  obtain rfl := H.exit_inj _ hr
  exact ⟨rfl, rfl, rfl, rfl, H.child_inj _ hy⟩

/-- One entrance arc above the bottom determines its unique input cell. -/
theorem enter_unique (hs : s ≠ 1) {i j : I} {a b : D}
    (hy : H.child i a = H.child j b) (he : H.enter i a = H.enter j b) :
    i = j ∧ a = b := by
  have hij : i = j := (H.check (fun h => (hs h).elim) hy he rfl).1
  subst j
  exact ⟨rfl, H.child_inj i hy⟩

/-- One exit arc above the bottom determines its unique input cell. -/
theorem exit_unique (hs : s ≠ 1) {i j : I} {a b : D}
    (hy : H.child i a = H.child j b) (he : H.exit i a = H.exit j b) :
    i = j ∧ a = b := by
  have hij : i = j := (H.check (fun h => (hs h).elim) hy.symm rfl he).2
  subst j
  exact ⟨rfl, H.child_inj i hy⟩

/-- The two endpoints of a center arc identify its unique input cell. -/
theorem both_unique {i j : I} {a b : D}
    (hl : H.enter i a = H.enter j b) (hr : H.exit i a = H.exit j b) :
    i = j ∧ a = b := by
  have hij : i = j := (H.check (fun _ => rfl) rfl hl hr).1
  subst j
  exact ⟨rfl, H.enter_inj i hl⟩

/-- Copy the root while sharing its row number. -/
def copies (C : Type) : Ports s I (C × D) (C × Y) (C × P) where
  child i a := (a.1, H.child i a.2)
  enter i a := (a.1, H.enter i a.2)
  exit i a := (a.1, H.exit i a.2)
  child_inj i _ _ h := Prod.ext (congrArg (@Prod.fst C Y) h) (H.child_inj i (congrArg Prod.snd h))
  enter_inj i _ _ h := Prod.ext (congrArg (@Prod.fst C P) h) (H.enter_inj i (congrArg Prod.snd h))
  exit_inj i _ _ h := Prod.ext (congrArg (@Prod.fst C P) h) (H.exit_inj i (congrArg Prod.snd h))
  disjoint i a b h := H.disjoint i a.2 b.2 (congrArg Prod.snd h)
  check h hy hl hr :=
    H.check h (congrArg Prod.snd hy) (congrArg Prod.snd hl) (congrArg Prod.snd hr)
  bottom hs _ _ _ _ h := Prod.ext (congrArg (@Prod.fst C P) h) (H.bottom hs (congrArg Prod.snd h))
  bottom_rev hs _ _ _ _ h := Prod.ext (congrArg (@Prod.fst C Y) h) (H.bottom_rev hs (congrArg Prod.snd h))

end Ports
end Matching
