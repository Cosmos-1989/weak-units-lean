module
public import Geometry.OuterArrowCorrespondence

@[expose] public section

/-! # Limiting cones on small families of localized mapping spaces -/
namespace WeakUnits.Geometry.Localization.Outer
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Theta.Positive.Rect.Multi (Fold)
open Theta.Positive.Rect.Multi.Presentation renaming folded → foldedTheory
open Theta.Positive.Rect.Algebra.DwyerKan renaming realize → realizeOuter
open Theta.Positive.Rect.Algebra.DwyerKan
open Rezk.Kan.Enriched.ViaModels
open SegalFibre (Detected detect)
variable {I : Type} {n : ℕ}

open Limits
namespace Arrows
variable (E : I → Tamsamani.Space.{1} 0)

abbrev family := Large.nerve (Indexed.family E)
abbrev coord (i : I) : family E ⟶ Large.nerve (E i) := Large.induced (Indexed.proj E i)

def gather {K : SSet.{1}} (f : ∀ i, K ⟶ Large.nerve (E i)) : K ⟶ family E where
  app a := ↾fun t i => (f i).app a t
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun t => funext fun i =>
    ConcreteCategory.congr_hom ((f i).naturality u) t

theorem gather_coord {K : SSet.{1}} (f : ∀ i, K ⟶ Large.nerve (E i)) (i : I) :
    gather E f ≫ coord E i = f i := rfl

theorem ext {K : SSet.{1}} {a b : K ⟶ family E} (h : ∀ i, a ≫ coord E i = b ≫ coord E i) :
    a = b :=
  SSet.hom_ext fun x => ConcreteCategory.hom_ext _ _ fun t => funext fun i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (h i) x) t

def limiting : IsLimit (Fan.mk (family E) (coord E)) :=
  Fan.IsLimit.mk _ (fun s => gather E s.proj) (fun s => gather_coord E s.proj)
    (fun s _ h => ext E fun i => (h i).trans (gather_coord E s.proj i).symm)

end Arrows

end
end WeakUnits.Geometry.Localization.Outer
