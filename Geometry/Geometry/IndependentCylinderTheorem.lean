module
public import Geometry.UniversalEndRealization
public import Geometry.UniversalLocalizations

@[expose] public section

/-! # Joint representation and localization for the prescribed mapping cylinder -/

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

/-- Keep the cylinder model and the strict inverse of the independent
problem fixed. The labelling is prescribed by the completed inclusion,
and the coherent comparison is stationary at its strict natural point. -/
theorem independent_cylinders :
    Direct.Presentation functor backward ∧ Comparison functor backward ∧
    LocalizedComparison functor backward ∧ Independent functor backward ∧
    Categories.Pair functor backward ∧
    (∀ A : source.Obj, Direct.Induced (U := A.val) (X := model.obj A)
      (((Forms.thetaForms 4).eta (FourNerve.nerve A.val)).seq
        (Positive.arrow (site 4) (Sites.readMap (unit (FourNerve.marks A.val)))))
      (model.labels A)) ∧
    ∀ {J : Ordinary.Category.{0,0}} (P : Ordinary.Fun J source.toCategory),
      ContractibleSpace (space (model.coherent P)) ∧
      Stationary (X := model.coherent P) (selected.centre P) ∧
      ∀ x : Ordinary.Factoring.Arrow J,
        RealizedEquivalence (model.evaluate P x) := by
  obtain ⟨a,b,c,d,e⟩ := joint model
  refine ⟨a,b,c,d,e,?_,?_⟩
  · intro A
    exact (congrArg (fun p => Direct.Induced (U := A.val) (X := model.obj A) p (model.labels A))
      (on_unit A)).mpr (model.induced A)
  intro J P
  exact ⟨(diagram_components model P).1,selected_fixed P,
    fun x => ((diagram_components model P).2.1 x).2⟩

end
end WeakUnits.Geometry.Localization.Wreath.Cylinders
