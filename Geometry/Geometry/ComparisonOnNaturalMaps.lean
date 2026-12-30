module
public import Geometry.AlgebraicNerveUnit

@[expose] public section

/-! # The five fixed-boundary tests for a natural comparison from a realized diagram -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Standard
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Cells Cells.Native Cells.Native.Levels
open Categories (Base weak)
open Theta.Indexed (ComponentComparison InducesLabel recognition_iff)
open CategoryTheory.ObjectProperty (homMk)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
variable (A : J ⥤ Source) (X : J ⥤ ThetaModels) (f : A ⋙ realization ⟶ X)
abbrev labelling := naturalLabels _ _ (compare A X f)

abbrev value (x : J) :
    Transform (FourNerve.real (A.obj x).val.val) (Sites.read (X.obj x).val.obj) :=
  readMap (f.app x).hom

abbrev presentation (x : J) :=
  (commonModel X x).toPresentation (target_injective X)

theorem induces (x : J) :
    InducesLabel (presentation X x) ((labelling A X f).mark x) (value A X f x) := by
  unfold InducesLabel
  apply congrArg
  apply NatMap.ext
  rintro (_|t) z
  · cases z
  rfl

theorem tests (x : J) :
    ComponentComparison ((labelling A X f).mark x) ↔ weak (thetaModels 4) (f.app x) := by
  have k := (complete_iff _).mp (X.obj x).val.property.1
  have t := (truncated_iff _).mp (X.obj x).val.property.2
  have w : weak (thetaModels 4) (f.app x) ↔ Realization.Pointwise (value A X f x) :=
    pointwise_fibrant (f.app x).hom ((A ⋙ realization).obj x).val.property.1.1
      (X.obj x).val.property.1.1
  exact Iff.trans ⟨fun c => InducesLabel.pointwise (presentation X x) k t c (induces A X f x),
    fun u => (induces A X f x).comparison u (A.obj x).val.property.recursive⟩ w.symm

theorem criterion :
    Compares (target_injective X) (compare A X f) (commonModel X) ↔
      ∀ x, weak (thetaModels 4) (f.app x) :=
  (compares_iff _ _ _).trans (forall_congr' (tests A X f))

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Standard
