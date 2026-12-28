module
public import WeakUnits.BinaryTwoCriterion

@[expose] public section

variable {width : Nat}

/-! # Cellwise translation in three dimensions -/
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

    {K : Layer A.next} {Y : Layer K.next} {l : d+1 < width}
    {q : Step p.next (Arrays.PointModel.level A') K}
    {Z : Layer Y.next} {o : d+2 < width}
    {s : Step q.next (Arrays.PointModel.level (Arrays.PointModel.level A')) Y}
    {V : FamilyOf (n := 3) (extend h (extend l (extend o (Native.constant Z (site 0)))))}
    {k : ProductCompatible (down (down (down V)))}
open Arrays.PointModel (level three layer gen two_ready two_resolved)

variable (u : LayerTest (n := 0) (down (down V)) k)
  (v : LayerTest (n := 1) (down V) u.products) (w : LayerTest (n := 2) V v.products)

include u v w in
theorem three_related : Related V = adjacent3 K Y Z h l o := by
  rw [adjacent_next V w.correct,two_related u v]
  rfl

def action3 (h : d < width) (l : d+1 < width) (o : d+2 < width)
    (m : Step s.next (indiscrete (level (level A')).next) Z) :=
  String.extendMap (action2 l o m) h

end Binary

end Native.Labels
end
end WeakUnits.Cells
