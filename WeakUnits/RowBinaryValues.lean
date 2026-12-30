module
public import WeakUnits.RowBinaryPair
public import WeakUnits.RowBinaryDiagonal

@[expose] public section

/-! # The Segal filler for a composable pair has the two original labels at every shape -/
namespace WeakUnits.Cells.Native.ModelFor.RowProduct
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {s t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
open ModelFor.Horizontal (diagram)
open ModelFor.Spine (asLeg asLeg_inj asLeg_face)
open Shift.Homs (H)
variable {U T : Model n}
open ModelFor.Endpoints (hom inc name source target edge as_name)
open Unital.Extension.Pin (segment unitStep)
open Rect.Prolong.Tables (Face)
open ModelFor.Spine (act Value edgeAt)
variable (p : Arrow U (hom r x y)) (q : Arrow U (hom r y z))
variable {k : Nat}
theorem along (i : Fin 3) (v : ((U.val.nerve PUnit.unit).obj t).obj k) :
    vertexAt (X := root r) (t := t) i (((asLeg (triangle r p q)).map.val t).app v) =
      ((asLeg (vertices r x y z i)).map.val t).app v :=
  Spine.leg_eq (X := root r) (t := t) (pick i) ((asLeg_face (triangle r p q) (pick i)).symm.trans
    (congrArg asLeg (corner r p q i))) v

theorem side (i : Fin 2) (v : ((U.val.nerve PUnit.unit).obj t).obj k) :
    edgeAt (X := root r) (t := t) i (((asLeg (triangle r p q)).map.val t).app v) =
      ((asLeg (sides r p q i)).map.val t).app v :=
  Spine.leg_eq (X := root r) (t := t) (unitStep i) ((asLeg_face (triangle r p q) (unitStep i)).symm.trans
    (congrArg asLeg (RowProduct.leg r p q i))) v

theorem labels (v : ((U.val.nerve PUnit.unit).obj t).obj k) :
    ((asLeg (triangle r p q)).map.val t).app v =
      String.bin (N := W.system) (((Shift.view p).map.val t).app v)
        (((Shift.view q).map.val t).app v) := by
  apply Spine.unique (X := root r) (m := 2) (t := t)
  · intro i
    refine (along r p q i v).trans ?_
    erw [Spine.vertex r]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · exact congrArg (fun f : Leg (Decoding.weakUnits U) (root r) 0 =>
        (f.map.val t).app (m := k) v) (as_name r U x)
    · exact congrArg (fun f : Leg (Decoding.weakUnits U) (root r) 0 =>
        (f.map.val t).app (m := k) v) (as_name r U y)
    · obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg (fun f : Leg (Decoding.weakUnits U) (root r) 0 =>
        (f.map.val t).app (m := k) v) (as_name r U z)
  · intro i
    refine (side r p q i v).trans ?_
    erw [Spine.edge r]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg (fun f : Leg (Decoding.weakUnits U) (root r) 1 =>
        (f.map.val t).app (m := k) v) (Endpoints.edge r p)
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg (fun f : Leg (Decoding.weakUnits U) (root r) 1 =>
        (f.map.val t).app (m := k) v) (Endpoints.edge r q)

end
end WeakUnits.Cells.Native.ModelFor.RowProduct
