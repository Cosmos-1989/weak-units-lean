module
public import Geometry.TupleFamilyNaturality
public import Geometry.ParameterEquivalence
public import Geometry.LiftedDetection

@[expose] public section

/-! # Constant diagrams and the induced comparison of mapping components -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices point_name)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
variable {a b : X _⦋0⦌}

theorem const_pair (K : SSet.{1}) (a b : X _⦋0⦌) :
    pairVertices (X := diagrams K X) (constant (X := X) K a) (constant (X := X) K b) =
      tuple K (pairVertices (X := X) a b) := by
  funext i
  fin_cases i <;> rfl

theorem const_image (K : SSet.{1}) (a : X _⦋0⦌) (f : X ⟶ Y) :
    ((ihom K).map f).app _ (constant (X := X) K a) = constant (X := Y) K (f.app _ a) := by
  rw [constant,Joyal.vertices_post,SSet.const_comp]
  rfl

open SSet.HomotopyCategory (mk)

theorem on_classes [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (a b : X _⦋0⦌) (h : Function.Bijective ((mapHomotopyCategory f).map
      (X := mk (X := X) a) (Y := mk (X := X) b))) :
    Function.Bijective (SSet.mapπ₀ (onPair f a b)) := by
  let e := edgeClasses (X := X) a b
  let d := edgeClasses (X := Y) (f.app _ a) (f.app _ b)
  apply (d.bijective.of_comp_iff' _).mp
  have r : d ∘ SSet.mapπ₀ (onPair f a b) = (mapHomotopyCategory f).map ∘ e :=
    funext (edgeClasses_natural f)
  rw [r]
  exact h.comp e.bijective

end
end WeakUnits.Geometry.Rectangular.Parameters
