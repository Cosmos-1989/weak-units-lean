module
public import WeakUnits.LiftEndEvaluation
public import WeakUnits.FactoringFunctor

@[expose] public section

/-! # Strict reindexing of the homotopy end and all its arrow evaluations -/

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

variable {I K : Ordinary.Category.{0,0}} (F : Ordinary.Fun I J)

def reindex : Map (R.coherent P) (R.coherent (along F P)) :=
  (R.diagram P).restrict (Ordinary.Factoring.map F)

theorem reindex_id : R.reindex P (Bar.ident J) = Pasting.identity (R.coherent P) := rfl

theorem reindex_comp (G : Ordinary.Fun K I) :
    R.reindex P (Bar.seq G F) = (R.reindex P F).thenMap (R.reindex (along F P) G) := rfl

theorem reindex_equiv : HEquiv (R.reindex P F) :=
  Pasting.Fillers.Acyclic.map (R.coherent_acyclic P) (R.coherent_acyclic _) _

private theorem evaluate_restrict {M N : Ordinary.Category.{0,0}} (Q : Bar.Diagram N)
    (f : Ordinary.Fun M N) (x : M.Obj) :
    (Q.restrict f).thenMap ((Q.reindex f).eval x) = Q.eval (f.obj x) := by
  apply Map.ext
  intro n b
  exact eq_of_heq (Sigma.mk.inj (congrArg (fun p : Bar.String N n =>
    (Sigma.mk p (b.val p (Pasting.Arrow.ident n)) :
      Σ p : Bar.String N n, (Q.obj p.first).obj n)) (Bar.String.post_const x n f))).2

theorem reindex_evaluate (x : Ordinary.Factoring.Arrow I) :
    (R.reindex P F).thenMap (R.evaluate (along F P) x) =
      R.evaluate P (Ordinary.Factoring.arrow F x) :=
  evaluate_restrict (R.diagram P) (Ordinary.Factoring.map F) x

end UniversalRealization
end
end WeakUnits.Theta.Direct
