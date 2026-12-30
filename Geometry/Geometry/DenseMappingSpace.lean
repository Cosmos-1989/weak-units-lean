module
public import Geometry.DenseDiagramAdjunction
public import Geometry.MappingSpaceParameterTest

@[expose] public section

/-! # Rectangular restriction induces a mapping-space equivalence into every dense target -/
namespace WeakUnits.Geometry.Sites.SiteKan.Quasi
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Categories (Base)
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi)
open WeakUnits.Geometry.Localization.Derived (Preserves descend raw)
open scoped WeakUnits.Geometry.Sites.PureAmbient
open WeakUnits.Geometry.Localization.Derived (UnitPrism unit_prism point triangle)
open MonoidalCategory
open Joyal.Flow (Adjoint)
open WeakUnits.Geometry.Localization.Derived (transposed adjunction units)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
open Bisimplicial.SegalFibre (Detected)
open Rectangular (onPair)
open WeakUnits.Geometry.Localization (isQuasi)
open SimplicialHo (named)
variable {P : PositiveDiagram W → Prop}

theorem Dense.mapping (d : Dense L P) (a b : (space W) _⦋0⦌)
    (e : represented P b) : Detected (onPair (restriction L) a b) := by
  have := isQuasi (presheaves W)
  have := isQuasi (presheaves V)
  refine Rectangular.Parameters.detected _ _ _ ?_
  intro K
  refine d.bijective L (named (SSet.const (X := K) (Y := space W) a))
    (SSet.const (Y := space W) b) ?_
  intro k
  have t : (SSet.const (X := K) (Y := space W) b).app _ k = b :=
    (SSet.unitHomEquiv (space W)).apply_symm_apply b
  rw [t]
  exact e

theorem Dense.original (d : Dense L P) (a : (space W) _⦋0⦌)
    (X : PositiveDiagram W) (e : P X) :
    Detected (onPair (restriction L) a (vertex X)) :=
  d.mapping L _ _ ⟨X,e,Joyal.Image.Linked.refl _⟩

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
