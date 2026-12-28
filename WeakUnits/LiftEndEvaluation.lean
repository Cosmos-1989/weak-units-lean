module
public import WeakUnits.CoherentLiftDiagram
public import WeakUnits.PrescribedLiftEquivalences
public import WeakUnits.ConeComponents

@[expose] public section

/-! # All evaluations of the coherent comparison with their prescribed restrictions -/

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

def evaluate (x : Ordinary.Factoring.Arrow J) : Map (R.coherent P) (R.lifts (P.map x.val)) :=
  (R.diagram P).eval x

theorem evaluations {x y : Ordinary.Factoring.Arrow J} (a : Cut x y) :
    Nonempty (Pasting.Homotopy (R.evaluate P x) ((R.evaluate P y).thenMap (R.onCut P a))) :=
  ⟨(R.diagram P).transfer a⟩

/-- Each projection to one arrow is an equivalence, even when the
indexing category is disconnected. -/
theorem eval_equiv (x : Ordinary.Factoring.Arrow J) : HEquiv (R.evaluate P x) :=
  Pasting.Fillers.Acyclic.map (R.coherent_acyclic P) (R.acyclic _) _

variable (t : (R.coherent P).obj 0)

def read (x : Ordinary.Factoring.Arrow J) :
    Transform (FourNerve.real (P.obj x.dom).val) (R.obj (P.obj x.cod)) :=
  Transform.forget (((R.evaluate P x).app t).val)

theorem read_over (x : Ordinary.Factoring.Arrow J) : R.over (P.map x.val) (R.read P t x) :=
  R.vertex _ _

theorem read_iff (x : Ordinary.Factoring.Arrow J) :
    Pointwise (R.read P t x) ↔ source.weak (P.map x.val) :=
  R.vertex_iff _ _

def atObject (a : J.Obj) : Transform (FourNerve.real (P.obj a).val) (R.obj (P.obj a)) :=
  R.read P t (idAt a)

theorem equivalent (a : J.Obj) : Pointwise (R.atObject P t a) := by
  apply (R.read_iff P t (idAt a)).mpr
  change source.weak (P.map (J.one a))
  rw [P.one]
  exact ids _

theorem at_name (a : J.Obj) :
    (insert (FourNerve.marks (P.obj a).val)).seq (arrow (site 4) (R.atObject P t a)) =
      R.name (P.obj a) := by
  refine (R.read_over P t (idAt a)).trans ?_
  change R.prescribed (P.map (J.one a)) = _
  rw [P.one]
  change (FourNerve.onNerve (StrictMap.ident (P.obj a).val)).seq _ = _
  rw [FourNerve.onNerve_id]
  rfl

end UniversalRealization
end
end WeakUnits.Theta.Direct
