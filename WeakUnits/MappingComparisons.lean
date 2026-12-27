module
public import WeakUnits.LocalizedHoms
public import WeakUnits.GlobularInverses
public import WeakUnits.LocalizationComparisons

@[expose] public section

/-! # Fixed-endpoint and composable-string comparisons for Theorem 1.2 and Section 15 -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1} {g : Hom X Y} {F : RelFun C D}

/-- The endpoints in the mapping spaces are the images of the specified
objects in the localization, with no choices of equivalent objects. -/
structure MappingComparison (F : RelFun C D) (h : Ids C) (k : Ids D) : Prop where
  localized : DK (CSS.induced F)
  maps : ∀ x y : C.Obj, Invertible (action F h k x y)
  classes : ∀ x y : C.Obj, Function.Injective (pcMap (action F h k x y) ()) ∧
    Function.Surjective (pcMap (action F h k x y) ())
  anyModel : ∀ {X Y : Space.{1} 1} {i : Hom (ordinary C) X} {j : Hom (ordinary D) Y}
    {g : Hom X Y}, Presents i → Presents j →
    Homotopic (i.comp g) ((onOrdinary F).comp j) → DK g

theorem mapping_comparison (h : Ids C) (k : Ids D) (d : Equivalence F) :
    MappingComparison F h k :=
  ⟨on_completions h k d, mapping_equivalence h k d,
    fun x y => (mapping_equivalence h k d x y).classes _, fun u v => via_presentations d u v⟩

open Cells.Native.Globular
open Tamsamani.Coordinates.Completion (realize)
open Tamsamani.Coordinates (discretize)
open Rewriting.Construction.Tower.Replacement (realizationFunctor sectionFunctor)

theorem theorem_1_2 :
    MappingComparison (realization 4) (identities 4) (globular_ids 4) ∧
    MappingComparison fromTheta (globular_ids 4) (identities 4) :=
  ⟨mapping_comparison _ _ theta_inverses.infinity,
   mapping_comparison _ _ theta_inverses.swap.infinity⟩

theorem section_13 :
    MappingComparison realizationFunctor source_ids theta_ids ∧
    MappingComparison sectionFunctor theta_ids source_ids :=
  ⟨mapping_comparison _ _ strict_theta,
   mapping_comparison _ _ Cells.Algebraic.theta_pair.swap.infinity⟩

theorem proposition_15_1 (n : Nat) :
    MappingComparison (realize n) (tam_ids n) (folded_ids n) ∧
    MappingComparison (discretize n) (folded_ids n) (tam_ids n) :=
  ⟨mapping_comparison _ _ (tamsamani n),mapping_comparison _ _ (discretization n)⟩

theorem corollary_15_2 :
    MappingComparison (toSets 4) (identities 4) (tam_ids 4) ∧
    MappingComparison fromSets (tam_ids 4) (identities 4) :=
  ⟨mapping_comparison _ _ sets_inverses.infinity,
   mapping_comparison _ _ sets_inverses.swap.infinity⟩

end
end WeakUnits.Rezk.Kan.MG
