module
public import Geometry.RawDKDetection
public import Geometry.RefinementOfUnit

@[expose] public section

/-! # A common natural resolution after applying the localization unit -/
namespace WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath Fibrant)
open Sites.Presented (topTheta completeTheta presheaves basic_iff fibrantDiagrams)
open scoped WeakUnits.Geometry.Sites.Presented
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Joyal.Marked (IsLocalization)
open Theta (theta)
variable {n : ℕ}
open Sites.Presented (Projects)
open Wreath.Resolution (Lifts theta_families family_iff)
open Ordinary (Change)
abbrev EndModels := RelFun (thetaModels 4) (thetaModels 4)

def readAll (F : EndModels) : Shape ⥤ Shape where
  obj X := (F.obj (P.localize.obj X)).obj
  map f := (F.map (P.localize.map f)).hom
  map_id X := congrArg (fun a => a.hom) ((P.localize.follow F).one X)
  map_comp f g := congrArg (fun a => a.hom) ((P.localize.follow F).mul f g)

def readAllChange {F G : EndModels} (p : Change F G) : readAll F ⟶ readAll G where
  app X := (p.val (P.localize.obj X)).hom
  naturality _ _ f := congrArg (fun a => a.hom) (p.natural (P.localize.map f))

theorem projects {F G : EndModels} {p : Change F G} (h : Lifts p) :
    Projects (readAllChange p) :=
  fun X t => h (P.localize.obj X) t

abbrev strict : Shape ⥤ Shape := readAll (back.follow send)

theorem inverse_models : DiagramInverses send back := by
  have h : DiagramInverses (Wreath.present 4) (Wreath.extract 4) := by
    unfold DiagramInverses
    rw [(Wreath.strict_present 4).1,(Wreath.strict_present 4).2]
    exact ⟨fun _ _ => .refl _,.refl _⟩
  exact Cells.DefinitionSeven.inverse.comp h

theorem resolved :
    ∃ (H : Shape ⥤ Shape) (p : H ⟶ strict) (q : H ⟶ P.replacement),
      Projects p ∧ Projects q := by
  obtain ⟨H,p,q,h,k⟩ := (theta_families _ _).mp (.rev inverse_models.2)
  exact ⟨readAll H,readAllChange p,readAllChange q,
    projects ((family_iff p).mp h),projects ((family_iff q).mp k)⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
