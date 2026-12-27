module
public import WeakUnits.BinaryUnitLaws

@[expose] public section

/-! # The action of arbitrary finite sheets of chosen weak units -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Native.String Family.Mark
open PureSite.Binary
namespace Chart

open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {w : Piece (paths E)} {i j m n : Nat} {x y z : Tile G}

open Pasting.Arc (atEnd Joins Rel)
open Binary.CollapseMap (twoDisk)
variable {X : Pre (theta 2)} {Y : Pre (siteCat 2)}
    (q : Presents X Y) (v : Comparison.Scene G Y 0)

variable (k : InjectiveFibrant X) (h : SegalFibrant (system 2) Y)
include k h

theorem row {A : Ink G} (s : Ribbon.Row A i w x)
    (l : ∀ j e, IsUnit q v (Tile.symbol (A j e))) : IsUnit q v x := by
  induction s with
  | single => exact l _ _
  | cons _ _ _ p ih => exact across q v k h p (l _ _) ih

variable {A B : Nat → Ink G}

def Units (A : Nat → Ink G) := ∀ n j e, IsUnit q v (Tile.symbol (A n j e))

theorem block (s : Sheet A i w j m x) (l : Units q v A) : IsUnit q v x := by
  induction s with
  | one s => exact row q v k h s (l _)
  | snoc _ r p ih => exact downwards q v k h p ih (row q v k h r (l _))

theorem front (s : Front A x m y) (l : Units q v A) : Equivalent v y x := by
  cases s with
  | zero => exact Rel.refl _
  | add a p => exact above q v k h p (block q v k h a l)

theorem back (s : Back B x m y) (l : Units q v B) : Equivalent v y x := by
  cases s with
  | zero => exact Rel.refl _
  | add a p => exact below q v k h p (block q v k h a l)

theorem action (s : Wrap A B m n x z) (l : Units q v A) (r : Units q v B) : Equivalent v x z := by
  obtain ⟨_,a,b⟩ := s
  exact Rel.symm (Rel.trans (back q v k h b r) (front q v k h a l))

end Chart

end
end WeakUnits.Cells.Plane
