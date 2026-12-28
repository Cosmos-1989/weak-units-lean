module
public import Geometry.QuasiLocalComparison

@[expose] public section

/-! # Strict functoriality for the action on two-endpoint arrow complexes -/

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

open SegalFibre (Detected)

variable (f : X ⟶ Y) (g : Y ⟶ Z) (a b : X _⦋0⦌)

def arrowsAt : MappingSpace X a b ⟶ SimplicialHo.diagrams Δ[1] X :=
  includeMaps (pairVertices (X := X) a b)

theorem pair_images :
    images f (pairVertices (X := X) a b) = pairVertices (X := Y) (f.app _ a) (f.app _ b) := by
  funext i
  unfold images pairVertices
  split <;> rfl

def onPair : MappingSpace X a b ⟶ MappingSpace Y (f.app _ a) (f.app _ b) :=
  sendMaps f _ _ (pair_images f a b)

theorem onPair_natural :
    onPair f a b ≫ arrowsAt (X := Y) (f.app _ a) (f.app _ b) =
      arrowsAt (X := X) a b ≫ (ihom Δ[1]).map f :=
  sendMaps_natural _ _ _ (pair_images f a b)

theorem onPair_unique (r : MappingSpace X a b ⟶ MappingSpace Y (f.app _ a) (f.app _ b))
    (e : r ≫ arrowsAt (X := Y) (f.app _ a) (f.app _ b) =
      arrowsAt (X := X) a b ≫ (ihom Δ[1]).map f) : r = onPair f a b := by
  let _ : Mono (arrowsAt (X := Y) (f.app _ a) (f.app _ b)) := includeMaps_mono _
  exact (cancel_mono _).mp (e.trans (onPair_natural _ _ _).symm)

theorem onPair_id : onPair (𝟙 X) a b = 𝟙 _ := by
  symm
  refine onPair_unique (𝟙 X) a b (𝟙 _) ?_
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  rfl

theorem onPair_comp :
    onPair (f ≫ g) a b = onPair f a b ≫ onPair g (f.app _ a) (f.app _ b) := by
  symm
  refine onPair_unique (f ≫ g) a b (onPair f a b ≫ onPair g (f.app _ a) (f.app _ b)) ?_
  rw [Functor.map_comp, Category.assoc]
  change _ ≫ onPair g (f.app _ a) (f.app _ b) ≫
    arrowsAt (X := Z) (g.app _ (f.app _ a)) (g.app _ (f.app _ b)) = _
  rw [onPair_natural, ← Category.assoc, onPair_natural, Category.assoc]

theorem onPair_detected [X.Quasicategory] [Y.Quasicategory] (h : Categorical f) :
    Detected (onPair f a b) :=
  sendMaps_detected h _ _ (pair_images f a b)

end
end WeakUnits.Geometry.Rectangular
