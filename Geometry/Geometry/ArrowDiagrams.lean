module
public import Geometry.SimplexEvaluation
public import Geometry.SegalFibrePullback

@[expose] public section

/-! # Evaluation on objects in the functor quasicategory from a simplex -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings push Detected detect_string)

open Large (encode decode simplex delta)
variable {P Q : SSet.{1}} {x : Vertices X m}

open CategoryTheory.Limits
open SimplicialHo (diagrams)

/-- Restriction along a vertex of the indexing simplex. -/
def atVertex (X : SSet.{1}) (i : Fin (m+1)) : diagrams Δ[m] X ⟶ X :=
  side _ i ≫ MonoidalClosed.uncurry (𝟙 (diagrams Δ[m] X))

theorem atVertex_comp (p : P ⟶ diagrams Δ[m] X) (i : Fin (m+1)) :
    p ≫ atVertex X i = side P i ≫ MonoidalClosed.uncurry p := by
  have e : Δ[m] ◁ p ≫ MonoidalClosed.uncurry (𝟙 (diagrams Δ[m] X)) =
      MonoidalClosed.uncurry p := by
    rw [← uncurry_natural_left,Category.comp_id]
  rw [atVertex,← Category.assoc,← side_pre,Category.assoc,e]

def includeMaps (x : Vertices X m) : Maps x ⟶ diagrams Δ[m] X :=
  MonoidalClosed.curry (evaluateSimplex x)

theorem uncurry_includeMaps (g : P ⟶ Maps x) :
    MonoidalClosed.uncurry (g ≫ includeMaps x) = Δ[m] ◁ g ≫ evaluateSimplex x := by
  rw [uncurry_natural_left,includeMaps,uncurry_curry]

theorem include_atVertex (x : Vertices X m) (i : Fin (m+1)) :
    includeMaps x ≫ atVertex X i = SSet.const (x i) := by
  rw [atVertex_comp,includeMaps,uncurry_curry]
  exact evaluate_fixed x i

theorem includeMaps_mono (x : Vertices X m) : Mono (includeMaps x) where
  right_cancellation {P} f g h := by
    apply (classified P x).injective
    apply Subtype.ext
    change Δ[m] ◁ f ≫ evaluateSimplex x = Δ[m] ◁ g ≫ evaluateSimplex x
    rw [← uncurry_includeMaps,← uncurry_includeMaps,h]

theorem classifying_include {f : P ⟶ diagrams Δ[m] X}
    (h : Fixed x (MonoidalClosed.uncurry f)) :
    classifying h ≫ includeMaps x = f := by
  rw [includeMaps,← curry_natural_left,evaluate_classifying,curry_uncurry]

theorem evaluate_natural (f : X ⟶ Y) (x : Vertices X m) :
    Δ[m] ◁ applyMap f x ≫ evaluateSimplex (images f x) = evaluateSimplex x ≫ f := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  exact congrArg (fun t : Grid Y m j.unop.len => t.app (decode z.1) (Delta.ident _))
    (applyMap_val f x z.2)

theorem include_natural (f : X ⟶ Y) (x : Vertices X m) :
    applyMap f x ≫ includeMaps (images f x) = includeMaps x ≫ (ihom Δ[m]).map f := by
  rw [includeMaps,← curry_natural_left,evaluate_natural,curry_natural_right,includeMaps]

end
end WeakUnits.Geometry.Rectangular
