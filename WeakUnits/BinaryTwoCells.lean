module
public import WeakUnits.BinaryLastCriterion

@[expose] public section

/-! # Cellwise translation in two dimensions -/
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
    {V : FamilyOf (n := 2) (extend h (extend l (Native.constant Y (site 0))))}
    {k : ProductCompatible (down (down V))}
open Arrays.PointModel (level two layer gen one_ready one_resolved)

def adjacent2 (K : Layer A.next) (Y : Layer K.next) (h : d < 4) (l : d+1 < 4) :=
  Adjacent K ⟨d,h⟩ rfl (Adjacent Y ⟨d+1,l⟩ rfl (fun _ => Eq))

def right2 (h : d < 4) (l : d+1 < 4) (j : S.P i a (f.map b) z)
    (m : Step q.next (indiscrete (level A').next) Y) : Prop :=
  (∀ t, ∃ x y, adjacent2 K Y h l z (A.op j x (p.val b y)) t) ∧
  ∀ (x x' : A.X a) (y y' : A'.X b),
    right1 l (b := bd y y') (low j x x' (p.val b y) (p.val b y')) m

def left2 (h : d < 4) (l : d+1 < 4) (j : S.P i (f.map b) a z)
    (m : Step q.next (indiscrete (level A').next) Y) : Prop :=
  (∀ t, ∃ y x, adjacent2 K Y h l z (A.op j (p.val b y) x) t) ∧
  ∀ (y y' : A'.X b) (x x' : A.X a),
    left1 l (b := bd y y') (low j (p.val b y) (p.val b y') x x') m

variable (u : LayerTest (n := 0) (down V) k) (v : LayerTest (n := 1) V u.products)

include u v in
theorem two_related : Related V = adjacent2 K Y h l := by
  rw [adjacent_next V v.correct,adjacent_last (down V) u.correct]
  rfl

def action2 (h : d < 4) (l : d+1 < 4) (m : Step q.next (indiscrete (level A').next) Y) :=
  String.extendMap (String.extendMap (topMap m) l) h

end Binary

end Native.Labels
end
end WeakUnits.Cells
