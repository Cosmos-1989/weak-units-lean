module
public import Geometry.CylinderOnGenerators

@[expose] public section

/-! # Mapping spaces of the strict source on the positive, pure and rectangular sites -/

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

def positive (U V : C.Obj) :=
  test U V ≫ derived (marks U) (value V)

def pureTest (U V : C.Obj) :=
  test U V ≫ derived (marks U) (value V) ≫ forget (marks U) (value V)

def rectangles (U V : C.Obj) :=
  test U V ≫ rectangular (marks U) (value V)

theorem through_pure (U V : C.Obj) :
    pureTest U V ≫ Sites.MarkedCompletion.rows (marks U) (value V) = rectangles U V := by
  unfold pureTest rectangles
  rw [Category.assoc,Category.assoc,Sites.MarkedCompletion.factors]

structure OnAllSites (a : IsLocalization (marked C) i)
    (p : ∀ x y : C.Obj, HomSpace x y ⟶ imageSpace i x y)
    (r : ∀ x y : C.Obj, imageSpace i x y ⟶ RealizedSpace (P := topTheta 4) (realize 4) x y) : Prop where
  left : Reads a p
  right : AtEndpoints (topTheta 4) (realize 4) p r
  strict : ∀ U V, ViaTest (topTheta 4) (realize 4) a U V (test U V) (r U V ≫ liftSmall (test U V))
  positive : ∀ U V, ViaTest (topTheta 4) (realize 4) a U V
    (positive U V) (r U V ≫ liftSmall (positive U V))
  pureSite : ∀ U V, ViaTest (topTheta 4) (realize 4) a U V
    (pureTest U V) (r U V ≫ liftSmall (pureTest U V))
  grid : ∀ U V, ViaTest (topTheta 4) (realize 4) a U V
    (rectangles U V) (r U V ≫ liftSmall (rectangles U V))

theorem on_all_sites (a : IsLocalization (marked C) i) : ∃ p r, OnAllSites a p r := by
  obtain ⟨p,h⟩ := reads_in_any_model a
  obtain ⟨r,e⟩ := choose_endpoints h computes
  exact ⟨p,r,h,e,fun U V => e.via h (compare U V).project.simplicial,
    fun U V => e.via h (compare U V).positive.simplicial,
    fun U V => e.via h (compare U V).pure.simplicial,
    fun U V => e.via h (compare U V).grid.simplicial⟩

end
end WeakUnits.Geometry.Localization.ByCylinders
