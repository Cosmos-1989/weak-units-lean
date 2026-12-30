module
public import Geometry.PrismOnTuples
public import Geometry.ExchangeDiagrams

@[expose] public section

/-! # A simplicial parameter for maps between constant diagrams -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices point_name)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
def constant (K : SSet.{1}) (a : X _⦋0⦌) : (diagrams K X) _⦋0⦌ :=
  vertices K X (SSet.const a)

def tuple (K : SSet.{1}) (x : Vertices X m) : Vertices (diagrams K X) m :=
  fun j => constant (X := X) K (x j)

theorem unconst (a : X _⦋0⦌) :
    uncurry (SSet.const (X := P) (Y := diagrams K X) (constant (X := X) K a)) =
      SSet.const (X := K ⊗ P) a := by
  change uncurry (Joyal.sole P ≫ pointIn (vertices K X (SSet.const a))) = _
  rw [uncurry_natural_left,point_name,curry',uncurry_curry]
  rfl

def cross (K P : SSet.{1}) (m : ℕ) :
    Δ[m] ⊗ (K ⊗ P) ≅ K ⊗ (Δ[m] ⊗ P) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _

def expand (f : Δ[m] ⊗ P ⟶ diagrams K X) : Δ[m] ⊗ (K ⊗ P) ⟶ X :=
  (cross K P m).hom ≫ uncurry f

theorem expand_side (f : Δ[m] ⊗ P ⟶ diagrams K X) (i : Fin (m+1)) :
    side _ i ≫ expand f = uncurry (side _ i ≫ f) := by
  rw [uncurry_natural_left]
  rfl

theorem fixed_iff (f : Δ[m] ⊗ P ⟶ diagrams K X) :
    Fixed (tuple K x) f ↔ Fixed x (expand f) := by
  constructor
  · intro h j
    rw [expand_side,h]
    exact unconst _
  · intro h j
    apply uncurry_injective
    rw [← expand_side,h]
    exact (unconst _).symm

end
end WeakUnits.Geometry.Rectangular.Parameters
