module
public import Geometry.PairedLocalizations
public import Geometry.ClassifyingComparisons
public import WeakUnits.GlobularInverses

@[expose] public section

/-! # The ordinary localized equivalences on the same functors as the higher comparisons -/

namespace WeakUnits.Geometry.Categories
open CategoryTheory
noncomputable section
universe u v w z

open Ordinary (RelFun LocalizedInverses)
open Cells Cells.Native
open Tamsamani.Recursive.Essential (tupleSets)
open Theta.Positive.Rect.Direct (models)

variable {A B : Ordinary.Relative.{1,0}} {F : RelFun A B} {G : RelFun B A}

/-- The two higher comparisons, the two topological comparisons on the
relative nerves, and the ordinary equivalence all use the given maps. -/
structure Comparison (F : RelFun A B) (G : RelFun B A) : Prop where
  higher : LocalizedInverses F G
  forward : Classifying.Comparison (Rezk.nerveMap F)
  backward : Classifying.Comparison (Rezk.nerveMap G)
  ordinary : Pair F G

theorem all (h : LocalizedInverses F G) : Comparison F G :=
  ⟨h,(Classifying.both h).1,(Classifying.both h).2,from_localized h⟩

theorem theorem_1_2 : Comparison (Globular.realization 4) Globular.fromTheta :=
  all Globular.theta_inverses

theorem folded : Comparison (Globular.folded 4) Globular.fromFolded :=
  all Globular.folded_inverses

theorem cellwise : Comparison Algebraic.realize Algebraic.choose :=
  all Algebraic.theorem_1_2

theorem proposition_15_1 (n : ℕ) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      Tamsamani.DetectsWeak F ∧ Tamsamani.DetectsWeak G ∧ Comparison F G := by
  obtain ⟨F,G,l,r,_,_,h⟩ := Tamsamani.proposition_15_1 n
  exact ⟨F,G,l,r,all h⟩

theorem corollary_15_2 : Comparison (Globular.toSets 4) Globular.fromSets :=
  all Globular.sets_inverses

theorem intrinsic_corollary :
    ∃ (F : RelFun Algebraic.source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) Algebraic.source),
      Ordinary.DiagramInverses F G ∧ Comparison F G := by
  obtain ⟨F,G,h,d⟩ := Algebraic.corollary_pair
  exact ⟨F,G,h,all d⟩

end
end WeakUnits.Geometry.Categories
