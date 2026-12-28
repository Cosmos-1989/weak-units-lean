module
public import WeakUnits.PairedHomSpaces

@[expose] public section

/-! # Splitting the product hom space at a prescribed pair of endpoints -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top top_iff truncated_prod)
open Pasting (HEquiv Truncated SimpIso)
open Assembly (twoIso binary_complete)
noncomputable section
variable {n : Nat}

variable {X Y : Pre (theta (n+1))}
    {x y : (ob (C := theta n) (X.prod Y)).obj 0}
    {a b : (ob (C := theta n) X).obj 0} {c d : (ob (C := theta n) Y).obj 0}
    (l : x = (a,c)) (r : y = (b,d))

def boundaryMap :
    Transform (hom (C := theta n) (X.prod Y) x y) ((hom X a b).prod (hom Y c d)) := by
  subst x y
  exact splitHom a b c d

theorem boundary_equiv : Realization.Pointwise (boundaryMap l r) := by
  subst x y
  exact split_equiv a b c d

theorem at_boundary {i : (theta n).Obj} {m : Nat}
    (v : ((hom (C := theta n) (X.prod Y) x y).obj i).obj m) :
    (((boundaryMap l r).val i).app v).1.val = v.val.1 ∧
    (((boundaryMap l r).val i).app v).2.val = v.val.2 := by
  subst x y
  exact ⟨rfl,rfl⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
