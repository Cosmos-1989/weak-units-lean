module
public import WeakUnits.BinaryTwoCriterion

@[expose] public section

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

variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < 4}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}

namespace Binary

open Arrays (LayerTest)
open Arrays.PointModel (indiscrete one topMap)
open Rect.Prolong.Tables (ProductCompatible)
variable {f : FaceMap T S} {i : Fin 4} {z : B} {p : Step f A' A}

    {K : Layer A.next} {Y : Layer K.next} {l : d+1 < 4}
    {q : Step p.next (Arrays.PointModel.level A') K}
    {Z : Layer Y.next} {o : d+2 < 4}
    {s : Step q.next (Arrays.PointModel.level (Arrays.PointModel.level A')) Y}
    {V : FamilyOf (n := 3) (extend h (extend l (extend o (Native.constant Z (site 0)))))}
    {k : ProductCompatible (down (down (down V)))}
open Arrays.PointModel (level three layer gen two_ready two_resolved)

def adjacent3 (K : Layer A.next) (Y : Layer K.next) (Z : Layer Y.next)
    (h : d < 4) (l : d+1 < 4) (o : d+2 < 4) :=
  Adjacent K ⟨d,h⟩ rfl (adjacent2 Y Z l o)

def right3 (h : d < 4) (l : d+1 < 4) (o : d+2 < 4) (j : S.P i a (f.map b) z)
    (m : Step s.next (indiscrete (level (level A')).next) Z) : Prop :=
  (∀ t, ∃ x y, adjacent3 K Y Z h l o z (A.op j x (p.val b y)) t) ∧
  ∀ (x x' : A.X a) (y y' : A'.X b),
    right2 l o (b := bd y y') (low j x x' (p.val b y) (p.val b y')) m

def left3 (h : d < 4) (l : d+1 < 4) (o : d+2 < 4) (j : S.P i (f.map b) a z)
    (m : Step s.next (indiscrete (level (level A')).next) Z) : Prop :=
  (∀ t, ∃ y x, adjacent3 K Y Z h l o z (A.op j (p.val b y) x) t) ∧
  ∀ (y y' : A'.X b) (x x' : A.X a),
    left2 l o (b := bd y y') (low j (p.val b y) (p.val b y') x x') m

variable (u : LayerTest (n := 0) (down (down V)) k)
  (v : LayerTest (n := 1) (down V) u.products) (w : LayerTest (n := 2) V v.products)

include u v w in
theorem three_related : Related V = adjacent3 K Y Z h l o := by
  rw [adjacent_next V w.correct,two_related u v]
  rfl

def action3 (h : d < 4) (l : d+1 < 4) (o : d+2 < 4)
    (m : Step s.next (indiscrete (level (level A')).next) Z) :=
  String.extendMap (action2 l o m) h

end Binary

end Native.Labels
end
end WeakUnits.Cells
