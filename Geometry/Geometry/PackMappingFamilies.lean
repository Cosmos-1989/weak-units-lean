module
public import Geometry.MappingSpaceParameterTest
public import Geometry.DirectedRepresentatives

@[expose] public section

/-! # Evaluation of the comparison with the two constant endpoints fixed -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices point_name)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
open Joyal.Flow (Represents)
open Joyal (directed)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}
def along (K : SSet.{1}) (x : Vertices X m) {v : Vertices (diagrams K X) m}
    (e : v = tuple K x) : Maps v ⟶ diagrams K (Maps x) :=
  eqToHom (congrArg Maps e) ≫ extract K x

theorem invert_along (K : SSet.{1}) (x : Vertices X m) {v : Vertices (diagrams K X) m}
    (e : v = tuple K x) : IsIso (along K x e) := by
  subst v
  have := invertible K x
  unfold along
  infer_instance

theorem read_along {v : Vertices (diagrams K X) m} (e : v = tuple K x)
    (f : P ⟶ Maps v) :
    read (f ≫ along K x e) = expand (Δ[m] ◁ f ≫ evaluateSimplex v) := by
  subst v
  rw [along,eqToHom_refl,Category.id_comp,read_extract]

abbrev fixed (K : SSet.{1}) (a b : X _⦋0⦌) :=
  MappingSpace (diagrams K X) (constant (X := X) K a) (constant (X := X) K b)

def pack (K : SSet.{1}) (a b : X _⦋0⦌) :
    fixed (X := X) K a b ⟶ diagrams K (MappingSpace X a b) :=
  along _ _ (const_pair (X := X) K a b)

theorem pack_iso (K : SSet.{1}) (a b : X _⦋0⦌) :
    IsIso (pack (X := X) K a b) :=
  invert_along _ _ (const_pair (X := X) K a b)

def strand (u : K ⟶ MappingSpace X a b) : Δ[1] ⊗ K ⟶ X :=
  Δ[1] ◁ u ≫ evaluateSimplex (pairVertices (X := X) a b)

theorem read_pack (f : P ⟶ fixed (X := X) K a b) :
    strand (uncurry (f ≫ pack (X := X) K a b)) = expand (strand f) :=
  read_along (const_pair (X := X) K a b) f

end
end WeakUnits.Geometry.Rectangular.Parameters
