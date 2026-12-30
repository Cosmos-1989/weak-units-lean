module
public import WeakUnits.GlobularRegions

@[expose] public section

/-! # The boundary criterion on a binary tree in every positive dimension -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
noncomputable section
variable {n : Nat}

theorem pair_pure (n : Nat) (i : Fin n) : Pure n (pair n i) := by
  rw [pair_eq]
  exact Binary.isPure n i

theorem binary_region (i : Fin n) (z : Tree n) (e : z.val = pair n i) :
    regionAt (n := n) (some z) = (system n).proper (some z) := by
  rw [pair_eq] at e
  have a : z = (⟨_,Binary.isPure n i⟩ : Tree n) := Subtype.ext e
  subst z
  exact (region_eq (n := n) _).trans (Binary.proper i).symm

theorem nonactive (i : Fin n) (z : Tree n) (e : z.val = pair n i) (x : Tree n)
    (f : (shapes n).hom (some x) (some z)) :
    (regionAt (n := n) (some z)).has (x := some x) f ↔ ¬ active n f.val := by
  erw [binary_region i z e]
  exact ((system n).proper_iff (x := some x) (z := some z) f).trans (not_congr (active_iff n f.val).symm)

theorem sections (i : Fin n) (z : Tree n) (e : z.val = pair n i) (x : Tree n)
    (f : (shapes n).hom (some x) (some z)) :
    ¬ active n f.val ↔ (faces (n := n) (some z)).has (x := some x) f ∨ lower n x.val :=
  (nonactive i z e x f).symm.trans (on_shape (x := some x) z f)

end
end WeakUnits.Theta.Positive.PureSite.Direct
