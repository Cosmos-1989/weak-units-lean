module
public import Geometry.FreeAttachmentModels
public import Geometry.CylinderLocalization

@[expose] public section

/-! # The four-dimensional representation theorem for the localized presheaf model category -/
namespace WeakUnits.Geometry.Localization.ByCylinders.Model
open CategoryTheory Opposite Categories
open HomotopicalAlgebra
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
noncomputable section
open Sites.Presented (topTheta)
abbrev P := topTheta 4
abbrev Space := Sites.Full (Theta.theta 4)
local instance : ModelCategory Space := Sites.Recognition.model P
abbrev forward := (realize 4).follow P.forget
abbrev backward := P.toModels.follow choose

abbrev image (U : CellModel.Model 4) : Space := forward.obj U

abbrev imageMap {U V : CellModel.Model 4} (f : CellModel.Arrow U V) : image U ⟶ image V :=
  forward.map f

theorem weak : weakEquivalences Space = P.tested := rfl

theorem objects (A : Space) : IsFibrant A ↔ Sites.Complete A ∧ Sites.Truncated A :=
  Sites.Recognition.fibrant P A

theorem values (U : CellModel.Model 4) : IsFibrant (image U) :=
  (objects _).mpr ((realize 4).obj U).property

theorem detection {U V : CellModel.Model 4} (f : CellModel.Arrow U V) :
    WeakEquivalence (imageMap f) ↔ f.read.cellDK :=
  (Sites.Recognition.on_fibrants P _ (values U) (values V)).trans (detect 4 f)

theorem theorem_1_1 (A : Space) (h : IsFibrant A) :
    ∃ U : CellModel.Model 4, ∃ f : image U ⟶ A,
      WeakEquivalence f ∧ ∃ g : A ⟶ image U, WeakEquivalence g ∧ Sites.Inverse f g := by
  obtain ⟨c,t⟩ := (objects A).mp h
  obtain ⟨U,f,w,g,v,e⟩ := ByCylinders.theorem_1_1 A c t
  exact ⟨U,f,(Sites.Recognition.on_fibrants P _ (values U) h).mpr w,g,
    (Sites.Recognition.on_fibrants P _ h (values U)).mpr v,e⟩

/-- In the localized model structure even an arbitrary presheaf maps
by a weak equivalence to the realization of a strict representative. -/
theorem arbitrary (A : Space) :
    ∃ U : CellModel.Model 4, ∃ f : A ⟶ image U, WeakEquivalence f := by
  obtain ⟨k,_,l⟩ := Sites.Recognition.replacement P A
  obtain ⟨U,_,_,g,w,_⟩ := theorem_1_1 _ k
  exact ⟨U,P.unit.app A ≫ g,by infer_instance⟩

end
end WeakUnits.Geometry.Localization.ByCylinders.Model
