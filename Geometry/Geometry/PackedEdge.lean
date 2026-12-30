module
public import Geometry.PackMappingFamilies

@[expose] public section

/-! # Reading the edge represented by a packed family -/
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
theorem point_edge (z : (MappingSpace X a b) _⦋0⦌) :
    SSet.yonedaEquiv ((ρ_ Δ[1]).inv ≫ strand (pointIn (K := MappingSpace X a b) z)) =
      (edgeAt z).edge := by
  rw [edgeAt_val]
  rfl

theorem strand_pre (u : K ⟶ MappingSpace X a b) (p : P ⟶ K) :
    strand (p ≫ u) = Δ[1] ◁ p ≫ strand u := by
  rw [strand,strand,MonoidalCategory.whiskerLeft_comp,Category.assoc]

theorem name_expanded (u : K ⟶ MappingSpace X a b)
    (v : 𝟙_ SSet ⟶ fixed (X := X) K a b) (e : v ≫ pack (X := X) K a b = curry' u) :
    (ρ_ Δ[1]).inv ≫ strand v = Joyal.transpose (strand u) := by
  have h := read_pack v
  rw [e,curry',uncurry_curry,strand_pre] at h
  apply uncurry_injective
  rw [uncurry_natural_left,Joyal.transpose,uncurry_curry]
  have t : (β_ K Δ[1]).hom ≫ strand u =
      (β_ K Δ[1]).hom ≫ Δ[1] ◁ (ρ_ K).inv ≫ Δ[1] ◁ (ρ_ K).hom ≫ strand u := by
    rw [← Category.assoc (Δ[1] ◁ (ρ_ K).inv),← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id,MonoidalCategory.whiskerLeft_id,Category.id_comp]
  rw [t,h]
  rfl

theorem packed_edge (z : (fixed (X := X) K a b) _⦋0⦌)
    (u : K ⟶ MappingSpace X a b)
    (e : (pack (X := X) K a b).app _ z = vertices K _ u) :
    (edgeAt z).edge = directed (strand u) := by
  rw [← point_edge,directed,← name_expanded u (pointIn (K := fixed (X := X) K a b) z)]
  rw [Joyal.point_of_vertex,e,point_name]

end
end WeakUnits.Geometry.Rectangular.Parameters
