module
public import WeakUnits.BinaryThreeCells

@[expose] public section

variable {width : Nat}

/-! # Binary Dwyer–Kan equivalences in dimension three -/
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
theorem right_three (j : S.P i a (f.map b) z) (m : Step s.next (indiscrete (level (level A')).next) Z)
    (e : Realizable V (three A' h l o) V (right (n := 3) j (action3 h l o m))) :
    Effective V (three A' h l o) V (right (n := 3) j (action3 h l o m)) ↔
      right3 h l o j m := by
  let r := rightRules (n := 2) h j (action2 l o m)
  have g := outerRight w (layer (A := A') (two_resolved l o (fun b => ⟨gen A' b⟩)) h)
    (by omega) (Mixed.extend_ready v (Mixed.extend_ready u (Mixed.ground _))) (two_ready _ _ _) a b
  refine (r.step g e).trans ?_
  erw [three_related u v w]
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun x' =>
    forall_congr' fun y => forall_congr' fun y' => ?_)
  exact right_two u v (b := bd y y') (low j x x' (p.val b y) (p.val b y')) m
    (r.descend x x' y y' e)

include u v w in
theorem left_three (j : S.P i (f.map b) a z) (m : Step s.next (indiscrete (level (level A')).next) Z)
    (e : Realizable (three A' h l o) V V (left (n := 3) j (action3 h l o m))) :
    Effective (three A' h l o) V V (left (n := 3) j (action3 h l o m)) ↔
      left3 h l o j m := by
  let r := leftRules (n := 2) h j (action2 l o m)
  have g := outerLeft w (layer (A := A') (two_resolved l o (fun b => ⟨gen A' b⟩)) h)
    (by omega) (Mixed.extend_ready v (Mixed.extend_ready u (Mixed.ground _))) (two_ready _ _ _) a b
  refine (r.step g e).trans ?_
  erw [three_related u v w]
  refine and_congr Iff.rfl (forall_congr' fun y => forall_congr' fun y' =>
    forall_congr' fun x => forall_congr' fun x' => ?_)
  exact left_two u v (b := bd y y') (low j (p.val b y) (p.val b y') x x') m
    (r.descend y y' x x' e)

end Binary

end Native.Labels
end
end WeakUnits.Cells
