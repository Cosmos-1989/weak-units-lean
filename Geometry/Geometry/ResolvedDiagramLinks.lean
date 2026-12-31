module
public import Geometry.DiagramLinksToModels

@[expose] public section

/-! # Replacing a zigzag by two natural projections on the actual diagrams -/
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
open Sites.Diagrams (WeakSpan WeakLeg Linked to_changes from_changes)
variable {J : Type} [Category.{0} J]
abbrev ModelDiagram (J : Type) [Category.{0} J] := RelFun (Sites.Diagrams.plain J) (thetaModels 4)

def forgetDiagram (F : ModelDiagram J) : J ⥤ Shape where
  obj j := (F.obj j).obj
  map f := (F.map f).hom
  map_id j := congrArg (fun a => a.hom) (F.one j)
  map_comp f g := congrArg (fun a => a.hom) (F.mul f g)

def forgetChange {F G : ModelDiagram J} (p : Change F G) :
    forgetDiagram F ⟶ forgetDiagram G where
  app j := (p.val j).hom
  naturality _ _ f := congrArg (fun a => a.hom) (p.natural f)

theorem Joined.resolve {A : J ⥤ Shape} {B : J ⥤ Base source} (h : Joined A (B ⋙ display)) :
    ∃ (M : J ⥤ Shape) (p : M ⟶ B ⋙ display) (q : M ⟶ A ⋙ P.replacement),
      Projects p ∧ Projects q := by
  obtain ⟨F,p,q,a,b⟩ := (theta_families _ _).mp (to_changes h.models)
  exact ⟨forgetDiagram F,forgetChange q,forgetChange p,
    (family_iff q).mp b,(family_iff p).mp a⟩

theorem comparison_iff (A : J ⥤ Shape) (B : J ⥤ Base source) :
    Joined A (B ⋙ display) ↔ Span A B := by
  refine ⟨fun h => ?_,Span.joined⟩
  obtain ⟨M,p,q,a,b⟩ := h.resolve
  obtain ⟨D,l,r,c,t⟩ := Sites.Presented.lift_unit (A.whiskerLeft P.unit) p q a b
  refine ⟨D,l,r,c,fun j => (basic_iff _).mp ((t (fibrantDiagrams _) j).mpr ?_)⟩
  have w := P.unit_weak (send.obj (B.obj j).val).property
  have k := (h.eligible j).mpr ((unit_iff _).mp w)
  exact (basic_iff _).mpr ((unit_iff _).mpr k)

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
