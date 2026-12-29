module
public import Geometry.DirectUnit

@[expose] public section

/-! # Equivalence after localizing the literal diagonal and derived Kan functors -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
open WeakUnits.Geometry.Multi (Diagrams diagrams)
open WeakUnits.Geometry.Multi.Global (unrestricted truncatedGrid indexed indexedMap)
open WeakUnits.Geometry.Multi.Global.Models (structureOn)
open Presented (completeTheta topTheta)
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open WeakUnits.Geometry.Multi.Global
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented

theorem all_laws (Q : Presented (product n)) : Rezk.WeakLaws (Models.all Q) :=
  Multi.pull_laws (Models.reindex_detects Q) Q.weak_laws

theorem all_ids (Q : Presented (product n)) : Rezk.Kan.MG.Ids (Models.all Q) :=
  Multi.pull_ids (Models.reindex_detects Q) Q.ids

scoped instance allMultiplicative (Q : Presented (product n)) :
    (Categories.weak (Models.all Q)).IsMultiplicative :=
  Strings.multiplicative (all_laws Q) (all_ids Q)

theorem direct_comparison {P : Presented (theta n)} {Q : Presented (product n)}
    (h : AtSites P Q (rho n).toFun) : Comparison (leftRelative h) (rightRelative h) :=
  compared (Strings.both ((direct_diagrams h).localize_both P.weak_laws (all_laws Q)
    P.ids (all_ids Q)))

abbrev direct (n : ℕ) := leftRelative (top n)
abbrev inverse (n : ℕ) := rightRelative (top n)

theorem on_truncated_models (n : ℕ) :
    LocalizedComparison (direct n) (inverse n) ∧ Independent (direct n) (inverse n) ∧
      Categories.Pair (direct n) (inverse n) :=
  ⟨(direct_comparison (top n)).localizedComparison,(direct_comparison (top n)).in_models,
    (direct_comparison (top n)).diagrams.localized.ordinary⟩

theorem on_complete_models (n : ℕ) :
    let F := leftRelative (full n)
    let G := rightRelative (full n)
    LocalizedComparison F G ∧ Independent F G ∧ Categories.Pair F G :=
  ⟨(direct_comparison (full n)).localizedComparison,(direct_comparison (full n)).in_models,
    (direct_comparison (full n)).diagrams.localized.ordinary⟩

end
end WeakUnits.Geometry.Sites.Rectangular
