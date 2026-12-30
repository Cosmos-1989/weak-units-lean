module
public import Geometry.PositiveToDiagramNerve
public import Geometry.EnrichedCategoryEquivalence
public import WeakUnits.EnrichedWeakLaws

@[expose] public section

/-! # The comparison maps on the original marked-nerve restriction for any small diagram -/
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
abbrev flatten := (reverse 3).follow fromTower
abbrev expand := toTower.follow (Enrichment.Extraction.functor 3)
abbrev raw := Categories.functor flatten.toFun
abbrev pure := MarkedCompletion.Enriched.nerve 3 ⋙ onPure

theorem identify : raw ⋙ (forget ⋙ Free.nerve) = pure := by
  change Categories.functor (reverse 3).toFun ⋙
    (Categories.functor fromTower.toFun ⋙ (forget ⋙ Free.nerve)) = _
  rw [pure_tower]
  rfl

variable (A : J ⥤ Enriched 3)

theorem diagram_eq : Diagrams.pureNerve (A ⋙ raw) = A ⋙ pure := by
  rw [← identify]
  rfl

def as_map (p : A ⋙ pure ⟶ T) : Diagrams.pureNerve (A ⋙ raw) ⟶ T :=
  eqToHom (diagram_eq A) ≫ p

theorem recover (p : A ⋙ pure ⟶ T) :
    eqToHom (diagram_eq A).symm ≫ as_map A p = p := by
  unfold as_map
  rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem natural {W : J ⥤ Pure} (p : A ⋙ pure ⟶ T) (r : T ⟶ W) :
    as_map A (p ≫ r) = as_map A p ≫ r := (Category.assoc _ _ _).symm

def Tested (h : PositiveFibrant T) (p : A ⋙ pure ⟶ T)
    (u : ∀ x, ObjectPresentation (T.obj x)) : Prop :=
  Compares h (as_map A p) u

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
