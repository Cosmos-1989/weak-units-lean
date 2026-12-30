module
public import Geometry.MappingFamilyClasses
public import Geometry.AdjunctionOnAllDiagrams

@[expose] public section

/-! # The two classes of an adjoint pair of families -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named)
open Joyal (vertices directed)
open Joyal.Flow (Represents push push_named Triangles Triangle Moves)
variable {X Y K P : SSet.{1}} {F : X ⟶ Y} {G : Y ⟶ X}
    {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}
    {a : X _⦋0⦌} {b : Y _⦋0⦌}
theorem name_image (K : SSet.{1}) (F : X ⟶ Y) (a : X _⦋0⦌) :
    name (X := Y) K (F.app _ a) = (push K F).obj (name (X := X) K a) := by
  unfold name
  rw [push_named,SSet.const_comp]

abbrev families (K : SSet.{1}) (a b : X _⦋0⦌) := π₀ (diagrams K (MappingSpace X a b))

def fromLeft [Y.Quasicategory] (K : SSet.{1}) (F : X ⟶ Y) (a : X _⦋0⦌) (b : Y _⦋0⦌) :
    families (X := Y) K (F.app _ a) b ≃
      ((push K F).obj (name (X := X) K a) ⟶ name (X := Y) K b) :=
  (classify (X := Y) _ _ _).trans (eqToIso (name_image K F a)).homFromEquiv

def intoRight [X.Quasicategory] (K : SSet.{1}) (G : Y ⟶ X) (a : X _⦋0⦌) (b : Y _⦋0⦌) :
    families (X := X) K a (G.app _ b) ≃
      (name (X := X) K a ⟶ (push K G).obj (name (X := Y) K b)) :=
  (classify (X := X) _ _ _).trans (eqToIso (name_image K G b)).homToEquiv

theorem fromLeft_rep [Y.Quasicategory] (u : K ⟶ MappingSpace Y (F.app _ a) b) :
    Represents (fromLeft K F a b (component u)) (directed (strand u)) :=
  (classified_by u).left (name_image K F a).symm

theorem intoRight_rep [X.Quasicategory] (v : K ⟶ MappingSpace X a (G.app _ b)) :
    Represents (intoRight K G a b (component v)) (directed (strand v)) :=
  (classified_by v).right (name_image K G b)

end
end WeakUnits.Geometry.Rectangular.Parameters
