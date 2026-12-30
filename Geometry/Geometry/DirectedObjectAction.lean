module
public import Geometry.DirectedPostcomposition
public import Geometry.AbsoluteDiagramExtension
public import Geometry.DirectedDerivedAdjunction

@[expose] public section

/-! # Naturality in the indexing simplicial set and action at each diagram -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {K : SSet.{1}}

theorem push_id (K X : SSet.{1}) : push K (𝟙 X) = 𝟭 _ := by
  rw [push,(ihom K).map_id,map_id]

theorem push_comp (K : SSet.{1}) (f : X ⟶ Y) (g : Y ⟶ Z) :
    push K (f ≫ g) = push K f ⋙ push K g := by
  unfold push
  rw [Functor.map_comp,map_comp]

theorem push_named (f : X ⟶ Y) (g : Y ⟶ T) :
    (push X g).obj (named f) = named (f ≫ g) := named_post _ _

theorem directed_post (p : Δ[1] ⊗ X ⟶ Y) (j : Y ⟶ Z) :
    ((ihom X).map j).app _ (directed p) = directed (p ≫ j) := by
  rw [directed,directed,transpose,transpose,← Category.assoc,curry_natural_right]
  rfl

theorem Triangle.pre {l r d : Δ[1] ⊗ X ⟶ Y} (p : Triangle l r d) (t : K ⟶ X) :
    Triangle (Δ[1] ◁ t ≫ l) (Δ[1] ◁ t ≫ r) (Δ[1] ◁ t ≫ d) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := p
  exact ⟨Δ[2] ◁ t ≫ s,rfl,rfl,rfl⟩

def Moves (p : Δ[1] ⊗ X ⟶ Y) {F G : Diag K X ⥤ Diag K Y} (α : F ⟶ G) : Prop :=
  ∀ g : K ⟶ X, Represents (α.app (named g)) (directed (Δ[1] ◁ g ≫ p))

variable {F G : Diag K X ⥤ Diag K Y} {p : Δ[1] ⊗ X ⟶ Y}

theorem moves_exists (l : F = push K (endAt _ 0 ≫ p)) (r : G = push K (endAt _ 1 ≫ p)) :
    ∃ α : F ⟶ G, Moves p α := by
  have a : F = mapHomotopyCategory (endAt _ 0 ≫ varyTarget p K) := by
    rw [target_end]; exact l
  have b : mapHomotopyCategory (endAt _ 1 ≫ varyTarget p K) = G := by
    rw [target_end]; exact r.symm
  refine ⟨eqToHom a ≫ sweep (varyTarget p K) ≫ eqToHom b,?_⟩
  intro g
  rw [NatTrans.comp_app,NatTrans.comp_app,cast,cast,← target_at]
  exact ((swept _ (vertices K X g)).right _).left _

end
end WeakUnits.Geometry.Joyal.Flow
