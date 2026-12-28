module
public import WeakUnits.StrictUniversalLift
public import WeakUnits.RestrictComparisons
public import WeakUnits.ChosenContraction

@[expose] public section

/-! # The strict comparison is a distinguished centre of the homotopy end -/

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
namespace Strict
variable {R} (w : R.Strict)

def sectionAt : Bar.Diagram.SectionAt (R.diagram P) where
  value x := w.choice (P.map x.val)
  comm s := w.compatible (P.map s.first) (P.map _) (P.map s.last) (factor P s)

def centre : (R.coherent P).obj 0 := (w.sectionAt P).point

theorem component (x : Ordinary.Factoring.Arrow J) :
    (R.evaluate P x).app (w.centre P) = w.choice (P.map x.val) :=
  (w.sectionAt P).evaluate x

theorem preserved {I : Ordinary.Category.{0,0}} (F : Ordinary.Fun I J) :
    (R.reindex P F).app (w.centre P) = w.centre (along F P) := rfl

theorem contraction :
    ∃ c : Pasting.Contraction (Pasting.Fillers.terminate (R.coherent P)),
      c.sectionMap = Pasting.Fillers.basepoint (w.centre P) :=
  Pasting.TrivialFibration.with_section (Pasting.Fillers.Acyclic.trivial (R.coherent_acyclic P))
    (Pasting.Fillers.basepoint (w.centre P)) (fun _ => rfl)

end Strict
end UniversalRealization
end
end WeakUnits.Theta.Direct
