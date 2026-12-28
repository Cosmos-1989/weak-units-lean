module
public import WeakUnits.UniversalPresentation
public import WeakUnits.RealizationCover
public import WeakUnits.AcyclicResolution

@[expose] public section

/-! # The contractible space of comparisons over a prescribed arrow -/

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
variable {A B : source.Obj} (f : source.Hom A B)

abbrev prescribed :=
  (FourNerve.onNerve f.val).seq (R.name B)

theorem valid : ((FourNerve.marks A.val).valid (R.obj B)).has (R.prescribed f).plain :=
  Realization.marked_pre (FourNerve.marked f.property) (R.name B) (R.marked B)

/-- A simplex of lifts fixes the prescribed positive map throughout. -/
def lifts : Simp :=
  (Pasting.Arc.fibre (Realization.project (FourNerve.marks A.val) (R.obj B))
    ⟨(R.prescribed f).plain,R.valid f⟩).toSimp

theorem acyclic : Acyclic (R.lifts f) :=
  Pasting.Fillers.acyclic_fibre (Realization.lifting _ (R.complete B)) _

def over (p : Transform (FourNerve.real A.val) (R.obj B)) : Prop :=
  (insert (FourNerve.marks A.val)).seq (arrow (site 4) p) = R.prescribed f

theorem vertex (t : (R.lifts f).obj 0) : R.over f (Transform.forget t.val) :=
  congrArg Mor.forget (congrArg Subtype.val (t.property.trans
    (((FourNerve.marks A.val).valid (R.obj B)).toSimp.constant_zero _)))

theorem relative {p q} (a : R.over f p) (b : R.over f q) :
    Realization.Fixed (FourNerve.marks A.val) p q :=
  Realization.unique _ (R.complete B) (a.trans b.symm)

theorem post_over {p : Transform (FourNerve.real A.val) (R.obj A)}
    (e : (insert (FourNerve.marks A.val)).seq (arrow (site 4) p) = R.name A) :
    R.over f (p.thenMap (R.map f)) :=
  (congrArg (fun q : Mor (FourNerve.nerve A.val) (restrict (site 4) (R.obj A)) =>
    q.seq (arrow (site 4) (R.map f))) e).trans (R.natural f)

end UniversalRealization
end
end WeakUnits.Theta.Direct
