module
public import Geometry.SliceResolution

@[expose] public section

/-! # Localizing all simplicial sets over a base by diagrams of sections -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}

local instance modelForSliceStraightening : ModelCategory SSet.{0} := model
open Ordinary (Change Zigzag DiagramInverses LocalizedInverses)

theorem start_over (X : Over (diagram S)) : start X ≫ proj X = X.hom :=
  factor.fac_app

def enterSlice (X : Over (diagram S)) : X ⟶ Over.mk (arrow (resolve X).map) :=
  Over.homMk (start X ≫ (counit (resolved X)).inv)
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (start_over X) n) x)

theorem enter_weak (X : Over (diagram S)) : WeakEquivalence (enterSlice X).left := by
  have h : WeakEquivalence (start X) := factor_weak _
  exact inferInstanceAs (WeakEquivalence (start X ≫ (counit (resolved X)).inv))

def sliceChange (S : Pasting.Simp) :
    Change (.identity (slice S)) ((resolution S).follow (includeBundle S)) where
  val := enterSlice
  weak := enter_weak
  natural {X Y} f := by
    apply Over.OverMorphism.ext
    exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (start_natural f) n) x

def enterBundle (M : Bundle S) : M.Hom (resolve (Over.mk (arrow M.map))) :=
  ⟨extract (start (Over.mk (arrow M.map))),congrArg extract (start_over (Over.mk (arrow M.map)))⟩

def bundleChange (S : Pasting.Simp) :
    Change (.identity (bundles S)) ((includeBundle S).follow (resolution S)) where
  val := enterBundle
  weak M := (bundle_weak (enterBundle M)).mpr ((Small.weak_map _).mp
    ((weak _).mp (factor_weak (Arrow.mk (arrow M.map)))))
  natural f := Subtype.ext (congrArg extract (start_natural ((includeBundle S).map f)))

theorem resolution_diagrams (S : Pasting.Simp) :
    DiagramInverses (resolution S) (includeBundle S) :=
  ⟨fun _ u => (Zigzag.step (sliceChange S)).pre u,.step (bundleChange S)⟩

abbrev liftSections (S : Pasting.Simp) := (resolution S).follow (straighten S)
abbrev takeDiagonal (S : Pasting.Simp) := (unstraighten S).follow (includeBundle S)

theorem slice_diagrams (S : Pasting.Simp) :
    DiagramInverses (liftSections S) (takeDiagonal S) :=
  (resolution_diagrams S).comp (family_diagrams S)

theorem slice_localization (S : Pasting.Simp) :
    LocalizedInverses (liftSections S) (takeDiagonal S) :=
  (slice_diagrams S).localize_both (slice_laws S) (diagram_laws S) (slice_ids S) (diagram_ids S)

end Sections
end
end WeakUnits.Geometry.KanQuillen
