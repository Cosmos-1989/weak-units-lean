module
public import Geometry.DerivedWordCalculus
public import WeakUnits.EnrichedComparisonProducts
public import WeakUnits.CompareLocalizedProducts

@[expose] public section

/-! # The comparisons of original and derived complexes respect Segal composition -/

namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Rezk.Kan
open WeakUnits.Geometry.Localization (HomSpace)
open WeakUnits.Geometry.Localization.Enrichment (presents)
open WeakUnits.Geometry.Bisimplicial.SegalFibre (Detected)
open scoped WeakUnits.Geometry.Sites
open TupleFrame (enter leave)
variable {I : Theta.Cat} (P : Presented I) {X Y : (Sites.models P.models).Obj}

open scoped WeakUnits.Geometry.Sites.Presented
open Rezk.Kan.Enriched
variable {Z : (Sites.models P.models).Obj}

abbrev productMap (X Y Z : (Sites.models P.models).Obj) :=
  Reflection.multiply (read X.obj) (read Y.obj) (read Z.obj)

theorem original_square (X Y Z : (Sites.models P.models).Obj) :
    MG.Square (Sites.identities P.models) X Y Z (P.productMap X Y Z)
      (P.originalMap X Y) (P.originalMap Y Z) (P.originalMap X Z) :=
  MG.descend_product P.parse_equivalence
    (P.comparison_under_points X Y).choose_spec.2.2
    (P.comparison_under_points Y Z).choose_spec.2.2
    (P.comparison_under_points X Z).choose_spec.2.2
    (direct_mul P.theory (presents P.theory) (P.agrees.parse.obj X)
      (P.agrees.parse.obj Y) (P.agrees.parse.obj Z))

abbrev derivedProduct (A B D : Full I) :=
  Reflection.composeMap P.theory (read A) (read B) (read D)

theorem extended_square (A B D : Full I) :
    MG.Square (Sites.identities P.models) (P.newObject A) (P.newObject B) (P.newObject D)
      (P.derivedProduct A B D) (P.extended A B) (P.extended B D) (P.extended A D) :=
  MG.Square.through (P.original_square (P.newObject A) (P.newObject B) (P.newObject D))
    (Reflection.extendMap P.theory (read A) (read B)) (Reflection.extendMap P.theory (read B) (read D))
    (Reflection.extendMap P.theory (read A) (read D))
    (Reflection.product_path P.theory (read A) (read B) (read D)).homotopic

theorem derived_square (A B D : Full I) :
    MG.Square P.ids A B D (P.derivedProduct A B D)
      (P.derivedMap A B) (P.derivedMap B D) (P.derivedMap A D) :=
  MG.descend_product P.comparison.diagrams.localized.higher.infinity
    (P.derived_comparison A B).choose_spec.2.2 (P.derived_comparison B D).choose_spec.2.2
    (P.derived_comparison A D).choose_spec.2.2 (P.extended_square A B D)

end
end WeakUnits.Geometry.Sites.Presented
