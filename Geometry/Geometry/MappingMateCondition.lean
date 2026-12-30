module
public import Geometry.MappingAdjointClasses

@[expose] public section

/-! # A criterion for mates in terms of actual two-simplices -/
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
/-- A geometric mate condition, with both families and the unit on the
three faces. It asks for a genuine two-simplex with those faces. -/
def Mates (F : X ⟶ Y) (G : Y ⟶ X) (η : Δ[1] ⊗ X ⟶ X) (a : X _⦋0⦌) (b : Y _⦋0⦌)
    (u : K ⟶ MappingSpace Y (F.app _ a) b) (v : K ⟶ MappingSpace X a (G.app _ b)) :=
  Triangle (Δ[1] ◁ (SSet.const (X := K) (Y := X) a) ≫ η) (strand u ≫ G) (strand v)

variable {u : K ⟶ MappingSpace Y (F.app _ a) b} {v : K ⟶ MappingSpace X a (G.app _ b)}

theorem Mates.pre (p : Mates F G η a b u v) (i : P ⟶ K) :
    Mates F G η a b (i ≫ u) (i ≫ v) := by
  unfold Mates at *
  rw [strand_pre,strand_pre]
  exact p.pre i

variable [X.Quasicategory] [Y.Quasicategory]

theorem mate_condition {d : push K F ⊣ push K G} (m : Moves η d.unit) :
    Mates F G η a b u v ↔
      d.homEquiv _ _ (fromLeft K F a b (component u)) = intoRight K G a b (component v) := by
  have i := m (SSet.const (X := K) (Y := X) a)
  have j := (fromLeft_rep (F := F) (a := a) u).map ((ihom K).map G)
  rw [Joyal.Flow.directed_post] at j
  have k := intoRight_rep (G := G) (b := b) v
  have := SimplicialHo.diagrams_quasi K X
  exact ⟨fun p => Triangle.comp p i j k, Joyal.Flow.triangle_of_comp i j k⟩

end
end WeakUnits.Geometry.Rectangular.Parameters
