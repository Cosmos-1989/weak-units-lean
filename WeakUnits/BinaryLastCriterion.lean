module
public import WeakUnits.BinaryLastCells

@[expose] public section

variable {width : Nat}

/-! # Equivalence of an action at the last two layers -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < width}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}

namespace Binary

open Arrays (LayerTest)
open Arrays.PointModel (indiscrete one topMap)
open Rect.Prolong.Tables (ProductCompatible)
variable {f : FaceMap T S} {i : Fin width} {z : B} {p : Step f A' A}
    {K : Layer A.next} {V : FamilyOf (n := 1) (extend h (Native.constant K (site 0)))}
    {k : ProductCompatible (down V)}

open Arrays.PointModel (layer base)
variable (u : LayerTest V k)

include u in
theorem right_last (j : S.P i a (f.map b) z) (m : Step p.next (indiscrete A'.next) K)
    (e : Realizable V (one A' h) V (right (n := 1) j (String.extendMap (topMap m) h))) :
    Effective V (one A' h) V (right (n := 1) j (String.extendMap (topMap m) h)) ↔
      right1 h j m := by
  let r := rightRules (n := 0) h j (topMap m)
  have g := outerRight u (layer (A := A') base h) (by omega)
    (Mixed.ground _) (Mixed.ground _) a b
  refine (r.step g e).trans ?_
  rw [adjacent_last V u.correct]
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun x' =>
    forall_congr' fun y => forall_congr' fun y' => ?_)
  exact (ground _ _ _ _).trans
    (right_unit (fun t : Cells.Hom K x x' =>
      K.op (low j x x' (p.val b y) (p.val b y')) t (m.val (bd y y') ())))

include u in
theorem left_last (j : S.P i (f.map b) a z) (m : Step p.next (indiscrete A'.next) K)
    (e : Realizable (one A' h) V V (left (n := 1) j (String.extendMap (topMap m) h))) :
    Effective (one A' h) V V (left (n := 1) j (String.extendMap (topMap m) h)) ↔
      left1 h j m := by
  let r := leftRules (n := 0) h j (topMap m)
  have g := outerLeft u (layer (A := A') base h) (by omega)
    (Mixed.ground _) (Mixed.ground _) a b
  refine (r.step g e).trans ?_
  rw [adjacent_last V u.correct]
  refine and_congr Iff.rfl (forall_congr' fun y => forall_congr' fun y' =>
    forall_congr' fun x => forall_congr' fun x' => ?_)
  exact (ground _ _ _ _).trans
    (left_unit (fun t : Cells.Hom K x x' =>
      K.op (low j (p.val b y) (p.val b y') x x') (m.val (bd y y') ()) t))

end Binary

end Native.Labels
end
end WeakUnits.Cells
