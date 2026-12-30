module
public import Geometry.NerveDiagramAdjunction
public import Geometry.AdjunctionOfUniversalUnit

@[expose] public section

/-! # The unit square of the derived adjunction from a triangle of prisms -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y X' Y' T : SSet.{1}} {i : X ⟶ X'} {j : Y ⟶ Y'}
    {f : X ⟶ Y} {g : Y ⟶ X} {F : X' ⟶ Y'} {G : Y' ⟶ X'}
    {q : Δ[1] ⊗ X ⟶ X} {p : Δ[1] ⊗ Y ⟶ X'} {w : Δ[1] ⊗ X' ⟶ X'}
open SimplicialHo
open Joyal.Prism (endAt Good)
def interchange (k : i ≫ F = f ≫ j) (T : SSet.{1}) :
    pull j T ⋙ pull f T ≅ pull F T ⋙ pull i T :=
  eqToIso (by rw [← pull_comp,← pull_comp,k])

/-- The unit triangle is tested on the ordinary source. Its middle edge
is whiskered by the left functor before passing to transformation classes. -/
theorem unit_square (k : i ≫ F = f ≫ j)
    {d : pull g T ⊣ pull f T}
    {τ : pull i T ⋙ pull g T ⟶ pull G T ⋙ pull j T}
    {u : 𝟭 _ ⟶ pull G T ⋙ pull F T}
    (a : Acts q d.unit) (b : Acts p τ) (c : Acts w u)
    (s : Triangle (q ≫ i) (Δ[1] ◁ f ≫ p) (Δ[1] ◁ i ≫ w)) (x : Diag X' T) :
    (pull i T).map (u.app x) =
      d.unit.app ((pull i T).obj x) ≫ (pull f T).map (τ.app x) ≫
        (interchange k T).hom.app ((pull G T).obj x) := by
  obtain ⟨t,rfl⟩ := (objectOfMap X' T).surjective x
  apply Eq.symm
  apply (s.post t).comp (a.after i t) _ (c.before i t)
  unfold interchange
  rw [eqToIso.hom,cast]
  exact (b.before f t).right _

theorem comparison_exists (l : endAt _ 0 ≫ p = g ≫ i) (r : endAt _ 1 ≫ p = j ≫ G)
    (T : SSet.{1}) :
    ∃ τ : pull i T ⋙ pull g T ⟶ pull G T ⋙ pull j T, Acts p τ :=
  action_exists (by rw [l,pull_comp]) (by rw [r,pull_comp])

theorem unit_exists (l : endAt _ 0 ≫ w = 𝟙 _) (r : endAt _ 1 ≫ w = F ≫ G) (T : SSet.{1}) :
    ∃ u : 𝟭 _ ⟶ pull G T ⋙ pull F T, Acts w u :=
  action_exists (by rw [l,pull_id]) (by rw [r,pull_comp])

end
end WeakUnits.Geometry.Joyal.Flow
