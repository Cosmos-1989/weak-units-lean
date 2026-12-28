module
public import Geometry.CylinderAtEndpoints

@[expose] public section

/-! # Component formulas independent of both comparison choices -/

namespace WeakUnits.Geometry.Localization.ByCylinders
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan hiding pre post
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Sites.Presented (allTheta thetaInclusion)
open Multi.Global (allComplete gridInclusion)
open Sites.MarkedCompletion.GlobularCylinder
open Joyal.Marked (IsLocalization)
variable {n : ℕ} {Y : SSet.{1}}

open Sites.Presented (topTheta)
open SegalFibre (Detected liftSmall)
open Sites (Mapping)
open SSet (π₀ mapπ₀)
open Large (upSet raiseComponents)
open Sites.MarkedCompletion (completed label labelled project derived forget rectangular)

variable {i : original C ⟶ Y}
    {p : ∀ x y : C.Obj, HomSpace x y ⟶ imageSpace i x y}
    {r : ∀ x y : C.Obj, imageSpace i x y ⟶ RealizedSpace (P := topTheta 4) (realize 4) x y}

theorem fully_faithful : Ordinary.FullyFaithful (realize 4).induced :=
  theta_comparison.diagrams.localized.higher.ordinary.1

def classes (U V : C.Obj) : C.loc.Hom U V ≃ π₀ (ordinaryMap U V) :=
  (topTheta 4).sourceWords fully_faithful U V

theorem classes_arrow {U V : C.Obj} (f : C.Hom U V) :
    classes U V (C.embed.map f) = Sites.component ((realize 4).map f).hom :=
  (topTheta 4).sourceWords_map fully_faithful f

theorem classes_comp {U V W : C.Obj} (f : C.loc.Hom U V) (g : C.loc.Hom V W) :
    classes U W (C.loc.mul f g) = Sites.compose (classes U V f) (classes V W g) :=
  (topTheta 4).sourceWords_comp fully_faithful f g

variable {a : IsLocalization (marked C) i}

theorem OnAllSites.formula (k : OnAllSites a p r) {U V : C.Obj} (w : C.loc.Hom U V) :
    mapπ₀ (r U V) (imageWord a w) = raiseComponents _ (classes U V w) :=
  k.right.image_word k.left fully_faithful w

theorem OnAllSites.unique (k : OnAllSites a p r) {q s} (b : OnAllSites a q s)
    (U V : C.Obj) : mapπ₀ (r U V) = mapπ₀ (s U V) := by
  funext z
  obtain ⟨w,rfl⟩ := (imageWord_bijective a U V).2 z
  exact (k.formula w).trans (b.formula w).symm

/-- For two strict arrows to agree after localization it suffices and is
necessary that their rectangular marked labellings lie in the same component. -/
theorem OnAllSites.equal_iff (k : OnAllSites a p r) {U V : C.Obj} (f g : C.Hom U V) :
    π₀.mk (imageArrow (i := i) f) = π₀.mk (imageArrow (i := i) g) ↔
      π₀.mk ((rectangles U V).app (op ⦋0⦌) (Sites.vertices _ _ ((realize 4).map f).hom)) =
        π₀.mk ((rectangles U V).app (op ⦋0⦌) (Sites.vertices _ _ ((realize 4).map g).hom)) := by
  have z := k.grid U V
  rw [← z.detected.simplicial.1.eq_iff,z.generators,z.generators,
    (raiseComponents _).injective.eq_iff]
  exact Iff.rfl

end
end WeakUnits.Geometry.Localization.ByCylinders
