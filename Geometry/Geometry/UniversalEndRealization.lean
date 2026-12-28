module
public import Geometry.CoherentCentres

@[expose] public section

/-! # Realization of the coherent end, its projections and all changes of index -/

namespace WeakUnits.Geometry.Localization.Wreath.Cylinders
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Change)
open Theta Theta.Site Theta.Positive
open Theta.Direct (spaces space_laws space_ids backward)
open WeakUnits.Cells WeakUnits.Cells.Algebraic WeakUnits.Cells.Native
open Sites.MarkedCompletion
open scoped WeakUnits.Geometry.Strings
open Pasting.Fillers (basepoint terminate)
open Direct (UniversalRealization)
open Bisimplicial
variable (R : UniversalRealization)

variable {J I : Ordinary.Category.{0,0}} (P : Ordinary.Fun J source.toCategory)

theorem diagram_components :
    ContractibleSpace (space (R.coherent P)) ∧
    (∀ x : Ordinary.Factoring.Arrow J,
      ContractibleSpace (space (R.lifts (P.map x.val))) ∧
      RealizedEquivalence (R.evaluate P x)) ∧
    ∀ {I : Ordinary.Category.{0,0}} (F : Ordinary.Fun I J),
      RealizedEquivalence (R.reindex P F) ∧
      ∀ x : Ordinary.Factoring.Arrow I,
        Geometry.realize (R.reindex P F) ≫
          Geometry.realize (R.evaluate (Ordinary.Factoring.along F P) x) =
          Geometry.realize (R.evaluate P (Ordinary.Factoring.arrow F x)) := by
  refine ⟨acyclic_space (R.coherent_acyclic P),
    fun x => ⟨acyclic_space (R.acyclic _),of_hequiv (R.eval_equiv P x)⟩,?_⟩
  intro I F
  refine ⟨of_hequiv (R.reindex_equiv P F),?_⟩
  intro x
  rw [← realize_comp,R.reindex_evaluate]
  rfl

theorem chosen {R : UniversalRealization} (w : R.Strict) (F : Ordinary.Fun I J) :
    Geometry.realize (R.reindex P F)
      (Geometry.vertex _ (w.centre P)) =
      Geometry.vertex _ (w.centre (Ordinary.Factoring.along F P)) :=
  (atSimplex_map (n := 0) (R.reindex P F) (w.centre P) _).trans
    (congrArg (Geometry.vertex _) (w.preserved P F))

end
end WeakUnits.Geometry.Localization.Wreath.Cylinders
