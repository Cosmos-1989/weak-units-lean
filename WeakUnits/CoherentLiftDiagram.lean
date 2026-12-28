module
public import WeakUnits.ComparisonRestriction
public import WeakUnits.FactoringCategory
public import WeakUnits.ConnectedConstants

@[expose] public section

/-! # The homotopy end of label-preserving comparisons over any small diagram -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Outer (CompleteSegal)
open Realization (Pointwise Presents insert)
open Realization.Lambda (link)
namespace UniversalRealization
variable (R : UniversalRealization)
open Pasting (Simp Map)
open Pasting.Fillers (Acyclic)
open Ordinary.Factoring
variable {J : Ordinary.Category.{0,0}} (P : Ordinary.Fun J source.toCategory)

variable {x y z : Ordinary.Factoring.Arrow J}

theorem factor (s : Cut x y) : P.map x.val =
    source.mul (source.mul (P.map s.first) (P.map y.val)) (P.map s.last) := by
  rw [s.eqn,P.mul,P.mul]

def onCut (s : Cut x y) : Map (R.lifts (P.map y.val)) (R.lifts (P.map x.val)) :=
  R.cut (P.map s.first) (P.map y.val) (P.map s.last) (factor P s)

theorem move_one (A B : source.Obj) :
    R.move (source.one A) (source.one B) = Pasting.identity _ := by
  unfold move
  change ((FourNerve.action (StrictMap.unital_id A.val)).into (R.obj B)).thenMap _ = _
  rw [FourNerve.action_id,R.one]
  rfl

private theorem whisker {X Y Z S T W : Pre (theta 4)}
    (a : Transform X Y) (b : Transform Y Z) (u : Transform S T) (v : Transform T W)
    {ab : Transform X Z} {uv : Transform S W}
    (h : ab = a.thenMap b) (k : uv = u.thenMap v) :
    ((b.into S).thenMap (u.out Y)).thenMap ((a.into T).thenMap (v.out X)) =
      (ab.into S).thenMap (uv.out X) := by
  subst ab
  subst uv
  rfl

theorem move_comp {A B C D E F : source.Obj} (a : source.Hom A B) (b : source.Hom B C)
    (u : source.Hom D E) (v : source.Hom E F) :
    (R.move b u).thenMap (R.move a v) = R.move (source.mul a b) (source.mul u v) :=
  whisker (FourNerve.action a.property) (FourNerve.action b.property) (R.map u) (R.map v)
    (FourNerve.action_seq a.property b.property) (R.mul u v)

def diagram : Bar.Diagram (cat J) where
  obj x := R.lifts (P.map x.val)
  res s := R.onCut P s
  unit {x n} t := by
    apply Subtype.ext
    have h : R.move (P.map (J.one x.dom)) (P.map (J.one x.cod)) = Pasting.identity _ := by
      rw [P.one,P.one,R.move_one]
    exact congrArg (fun u => u.app t.val) h
  comp {x y z n} a b t := by
    apply Subtype.ext
    have h := R.move_comp (P.map a.first) (P.map b.first) (P.map b.last) (P.map a.last)
    rw [← P.mul,← P.mul] at h
    exact congrArg (fun u => u.app t.val) h

def coherent : Simp := (R.diagram P).limit

theorem coherent_acyclic : Acyclic (R.coherent P) :=
  Bar.Diagram.Base.limit_acyclic (P := R.diagram P) (fun _ => R.acyclic _)

end UniversalRealization
end
end WeakUnits.Theta.Direct
