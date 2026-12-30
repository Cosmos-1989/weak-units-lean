module
public import Geometry.DirectedUnitSquare
public import Geometry.UniversalDiagramArrow

@[expose] public section

/-! # Transfer of diagram adjunctions through a resolution -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y X' Y' T : SSet.{1}} {i : X ⟶ X'} {j : Y ⟶ Y'}
    {f : X ⟶ Y} {g : Y ⟶ X} {F : X' ⟶ Y'} {G : Y' ⟶ X'}
    {q : Δ[1] ⊗ X ⟶ X} {p : Δ[1] ⊗ Y ⟶ X'} {w : Δ[1] ⊗ X' ⟶ X'}
open SimplicialHo
open Joyal.Prism (endAt Good)
variable {U : X _⦋1⦌ → Prop} {V : Y _⦋1⦌ → Prop}
open Joyal.Marked (IsLocalization)

theorem universal_action [T.Quasicategory]
    (r : Resolution Y) (h : r.MarkedUnit V) (m : IsLocalization V j)
    {τ : pull i T ⋙ pull g T ⟶ pull G T ⋙ pull j T} (a : Acts p τ)
    (v : Good (Δ[1] ◁ r.op ≫ p)) (x : Diag X' T) (y : Diag Y' T) :
    Function.Bijective (fun b : (pull G T).obj x ⟶ y => τ.app x ≫ (pull j T).map b) := by
  refine r.universal h m (τ.app x) ?_ y
  obtain ⟨t,rfl⟩ := (objectOfMap X' T).surjective x
  exact a.map_iso r.op t (fun z => (v z).map t)

/-- A prescribed unit exhibits the adjunction in every represented diagram
category. This includes all parameter categories as targets. -/
structure Adjoint (F : X' ⟶ Y') (G : Y' ⟶ X') (w : Δ[1] ⊗ X' ⟶ X') : Prop where
  start : endAt _ 0 ≫ w = 𝟙 _
  finish : endAt _ 1 ≫ w = F ≫ G
  representable : ∀ T : SSet.{1}, T.Quasicategory →
    ∃ d : pull G T ⊣ pull F T, Acts w d.unit

theorem transfer (l : IsLocalization U i) (m : IsLocalization V j)
    (k : i ≫ F = f ≫ j) {ε : Δ[1] ⊗ Y ⟶ Y} (d : Triangles f g q ε)
    (r : Resolution Y) (h : r.MarkedUnit V)
    (a : endAt _ 0 ≫ p = g ≫ i) (b : endAt _ 1 ≫ p = j ≫ G)
    (v : Good (Δ[1] ◁ r.op ≫ p))
    (c : endAt _ 0 ≫ w = 𝟙 _) (e : endAt _ 1 ≫ w = F ≫ G)
    (s : Triangle (q ≫ i) (Δ[1] ◁ f ≫ p) (Δ[1] ◁ i ≫ w)) : Adjoint F G w := by
  refine ⟨c,e,?_⟩
  intro T t
  obtain ⟨_,_⟩ := full_pull l T
  obtain ⟨B,y,_⟩ := d.adjunction T
  obtain ⟨τ,z⟩ := comparison_exists a b T
  obtain ⟨u,pw⟩ := unit_exists c e T
  have E := KanDerivation.transfer B (pull i T) (pull j T) τ (interchange k T) u
    (universal_action r h m z v) (unit_square k y z pw s)
  exact ⟨E.adj,E.unit.symm ▸ pw⟩

end
end WeakUnits.Geometry.Joyal.Flow
