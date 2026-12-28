module
public import WeakUnits.ProjectNaturality

@[expose] public section

/-! # Whiskering a lift while fixing the prescribed composite -/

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
variable {A B C D : source.Obj} (l : source.Hom A B) (f : source.Hom B C)
  (r : source.Hom C D) {g : source.Hom A D}

def base (f : source.Hom B C) :
    ((FourNerve.marks B.val).valid (R.obj C)).toSimp.obj 0 :=
  ⟨(R.prescribed f).plain,R.valid f⟩

def moveBase :
    Map ((FourNerve.marks B.val).valid (R.obj C)).toSimp
      ((FourNerve.marks A.val).valid (R.obj D)).toSimp :=
  ((FourNerve.marked l.property).pre (R.obj C)).thenMap
    ((FourNerve.marks A.val).post (R.map r))

def move :
    Map ((FourNerve.real B.val).maps (R.obj C)) ((FourNerve.real A.val).maps (R.obj D)) :=
  ((FourNerve.action l.property).into (R.obj C)).thenMap ((R.map r).out _)

theorem moves (e : g = source.mul (source.mul l f) r) :
    (R.moveBase l r).app (R.base f) = R.base g := by
  subst g
  apply Subtype.ext
  have h : R.prescribed (source.mul (source.mul l f) r) =
      ((FourNerve.onNerve l.val).seq (FourNerve.onNerve f.val)).seq
        ((R.name C).seq (arrow (site 4) (R.map r))) := by
    rw [R.natural]
    change (FourNerve.onNerve ((l.val.seq f.val).seq r.val)).seq (R.name D) = _
    rw [FourNerve.onNerve_seq,FourNerve.onNerve_seq]
    rfl
  exact congrArg Mor.plain h.symm

theorem move_square :
    (R.move l r).thenMap (Realization.project (FourNerve.marks A.val) (R.obj D)) =
      (Realization.project (FourNerve.marks B.val) (R.obj C)).thenMap (R.moveBase l r) :=
  congrArg (fun p => p.thenMap ((FourNerve.marks A.val).post (R.map r)))
    (Realization.project_pre (FourNerve.marked l.property) (R.obj C))

def cut (e : g = source.mul (source.mul l f) r) : Map (R.lifts f) (R.lifts g) :=
  Realization.onFibre (R.move l r) (R.moveBase l r) (R.move_square l r) (R.moves l f r e)

end UniversalRealization
end
end WeakUnits.Theta.Direct
