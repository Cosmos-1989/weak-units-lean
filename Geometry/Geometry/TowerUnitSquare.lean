module
public import Geometry.CylinderNerveLabel

@[expose] public section

/-! # The comparison square over the common tower with the specified insertion on both sides -/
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
private theorem transport {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    {F G : J ⥤ C} (e : F = G) {N : C ⥤ D} {R : C ⥤ E} (H : E ⥤ D) (u : N ⟶ R ⋙ H) :
    eqToHom (congrArg (fun s => s ⋙ N) e) ≫ CategoryTheory.Functor.whiskerLeft G u =
      CategoryTheory.Functor.whiskerLeft F u ≫
        CategoryTheory.Functor.whiskerRight (eqToHom (congrArg (fun s => s ⋙ R) e)) H := by
  subst G
  simp
  exact (Category.comp_id _).symm

variable (A : J ⥤ Enriched 3)

theorem on_towers :
    (A ⋙ raw) ⋙ Categories.functor toTower.toFun = A ⋙ Categories.functor (reverse 3).toFun :=
  congrArg (fun s => A ⋙ s) over_towers

theorem model_eq : (A ⋙ raw) ⋙ Standard.cylinders = A ⋙ fibrant :=
  by
    change ((A ⋙ raw) ⋙ Categories.functor toTower.toFun) ⋙ onTowers =
      (A ⋙ Categories.functor (reverse 3).toFun) ⋙ onTowers
    rw [on_towers]

theorem square :
    eqToHom (diagram_eq A) ≫ CategoryTheory.Functor.whiskerLeft A insertion =
      CategoryTheory.Functor.whiskerLeft (A ⋙ raw) Standard.cylindricalUnit ≫
        CategoryTheory.Functor.whiskerRight (eqToHom (model_eq A)) toPure := by
  rw [unit_eq]
  exact transport (on_towers A) (N := globularPure) (R := onTowers) toPure towerUnit

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
