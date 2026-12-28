module
public import Geometry.PrismOnTuples

@[expose] public section

/-! # A homotopy on every fixed-vertex simplex space -/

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

open SegalFibre (strings)
open MG (endsOf)
open SSet (π₀ Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}
open Large (encode decode)
open Joyal.Prism (endAt)
variable {x : Vertices X m} {y : Vertices Y m} {p q : X ⟶ Y}

variable {u : Δ[1] ⊗ X ⟶ Y}

theorem start_move (h : Stationary u x y) (e : images p x = y) (l : endAt X 0 ≫ u = p) :
    SSet.ι₀ ≫ classifying (move_fixed h) = sendMaps p x y e := by
  apply (classified _ y).injective
  apply Subtype.ext
  change Δ[m] ◁ (_ ≫ _) ≫ _ = Δ[m] ◁ sendMaps p x y e ≫ evaluateSimplex y
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, evaluate_classifying,
    ← Category.assoc, move_start, Category.assoc, l, evaluate_send]

theorem finish_move (h : Stationary u x y) (e : images q x = y) (r : endAt X 1 ≫ u = q) :
    SSet.ι₁ ≫ classifying (move_fixed h) = sendMaps q x y e := by
  apply (classified _ y).injective
  apply Subtype.ext
  change Δ[m] ◁ (_ ≫ _) ≫ _ = Δ[m] ◁ sendMaps q x y e ≫ evaluateSimplex y
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, evaluate_classifying,
    ← Category.assoc, move_finish, Category.assoc, r, evaluate_send]

def onTuples (h : Stationary u x y) (e : images p x = y) (v : images q x = y)
    (l : endAt X 0 ≫ u = p) (r : endAt X 1 ≫ u = q) :
    SSet.Homotopy (sendMaps p x y e) (sendMaps q x y v) := by
  refine ⟨classifying (move_fixed h), start_move h e l, finish_move h v r, ?_⟩
  ext _ z
  exact False.elim z.1.property

theorem onTuples_path (h : Stationary u x y) (e : images p x = y) (v : images q x = y)
    (l : endAt X 0 ≫ u = p) (r : endAt X 1 ≫ u = q) :
    Large.Path (sendMaps p x y e) (sendMaps q x y v) :=
  .rel _ _ ⟨onTuples h e v l r⟩

end
end WeakUnits.Geometry.Rectangular
