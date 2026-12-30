module
public import Geometry.EnrichedPathsCriterion

@[expose] public section

/-! # Representatives of whole diagrams with simultaneous reflection of every marked arrow -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Categories (Base weak)
open Ordinary (RelFun Relative)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse built onFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
open scoped WeakUnits.Geometry.RecursiveEnrichment
open MarkedCompletion.GlobularCylinder (weakUnits marked)
open MarkedCompletion (label)
open Theta.Positive.PureSite
open Ordinary (DiagramInverses)
open Enrichment.Reconstruction (single_refinement)
open WeakUnits.Geometry.RecursiveEnrichment.Realization (backward)
open WeakUnits.Geometry.RecursiveEnrichment
open WeakUnits.Geometry.Multi (fromTheta toTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open WeakUnits.Geometry.Localization (ExactMarks theta_marks complete_marks tamsamani_marks)

variable {D : Relative.{1,0}} [(weak D).IsMultiplicative]

theorem same_class {X Y : J ⥤ Base D} (d : ExactMarks D) (h : Linked X Y)
    {i j : J} (a : i ⟶ j) : weak D (X.map a) ↔ weak D (Y.map a) := by
  induction h with
  | rel _ _ u => exact WeakLeg.detects u d a
  | refl => exact Iff.rfl
  | symm _ _ _ r => exact r.symm
  | trans _ _ _ _ _ r s => exact r.trans s

variable {F : RelFun (Enrichment.relative 3) D} {G : RelFun D (Enrichment.relative 3)}

def Represents (X : J ⥤ Base D) (A : J ⥤ Enriched 3)
    (F : RelFun (Enrichment.relative 3) D) : Prop :=
  Linked X (A ⋙ Categories.functor F.toFun) ∧
    (∀ {i j : J} (a : i ⟶ j), weak D (X.map a) ↔ weak (Enrichment.relative 3) (A.map a)) ∧
    ∀ B : J ⥤ Enriched 3, Linked X (B ⋙ Categories.functor F.toFun) ↔ Span ![B,A]

theorem representative (d : ExactMarks D) (e : DiagramInverses F G) (X : J ⥤ Base D) :
    Represents X (X ⋙ Categories.functor G.toFun) F := by
  obtain ⟨l,r⟩ := chosen_representative single_refinement e X
  refine ⟨l,fun a => ?_,fun B => (r B).trans span_iff.symm⟩
  exact ⟨fun u => G.weak _ u,fun v => (same_class d l a).mpr (F.weak _ v)⟩

theorem theta (X : J ⥤ ThetaModels) :
    Represents X (X ⋙ Categories.functor reconstruct.toFun)
      RecursiveEnrichment.Realization.fibrant :=
  representative (theta_marks 4) inverses X

theorem fourfold (X : J ⥤ Base (Multi.complete 4)) :
    Represents X (X ⋙ Categories.functor gridBack.toFun) grid :=
  representative (complete_marks 4) grid_inverses X

theorem discrete (X : J ⥤ Base (Multi.tamsamani 4)) :
    Represents X (X ⋙ Categories.functor setsBack.toFun) sets :=
  representative (tamsamani_marks 4) set_inverses X

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
