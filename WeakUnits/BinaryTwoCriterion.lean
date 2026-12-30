module
public import WeakUnits.BinaryTwoCells

@[expose] public section

variable {width : Nat}

/-! # Binary Dwyer–Kan equivalences in dimension two -/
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
    {V : FamilyOf (n := 2) (extend h (extend l (Native.constant Y (site 0))))}
    {k : ProductCompatible (down (down V))}
open Arrays.PointModel (level two layer gen one_ready one_resolved)

variable (u : LayerTest (n := 0) (down V) k) (v : LayerTest (n := 1) V u.products)

include u v in
theorem right_two (j : S.P i a (f.map b) z) (m : Step q.next (indiscrete (level A').next) Y)
    (e : Realizable V (two A' h l) V (right (n := 2) j (action2 h l m))) :
    Effective V (two A' h l) V (right (n := 2) j (action2 h l m)) ↔
      right2 h l j m := by
  let r := rightRules (n := 1) h j (String.extendMap (topMap m) l)
  have g := outerRight v (layer (A := A') (one_resolved l (fun b => ⟨gen A' b⟩)) h)
    (by omega) (Mixed.extend_ready u (Mixed.ground _)) (one_ready _ _) a b
  refine (r.step g e).trans ?_
  erw [two_related u v]
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun x' =>
    forall_congr' fun y => forall_congr' fun y' => ?_)
  exact right_last u (b := bd y y') (low j x x' (p.val b y) (p.val b y')) m
    (r.descend x x' y y' e)

include u v in
theorem left_two (j : S.P i (f.map b) a z) (m : Step q.next (indiscrete (level A').next) Y)
    (e : Realizable (two A' h l) V V (left (n := 2) j (action2 h l m))) :
    Effective (two A' h l) V V (left (n := 2) j (action2 h l m)) ↔
      left2 h l j m := by
  let r := leftRules (n := 1) h j (String.extendMap (topMap m) l)
  have g := outerLeft v (layer (A := A') (one_resolved l (fun b => ⟨gen A' b⟩)) h)
    (by omega) (Mixed.extend_ready u (Mixed.ground _)) (one_ready _ _) a b
  refine (r.step g e).trans ?_
  erw [two_related u v]
  refine and_congr Iff.rfl (forall_congr' fun y => forall_congr' fun y' =>
    forall_congr' fun x => forall_congr' fun x' => ?_)
  exact left_last u (b := bd y y') (low j (p.val b y) (p.val b y') x x') m
    (r.descend y y' x x' e)

end Binary

end Native.Labels
end
end WeakUnits.Cells
