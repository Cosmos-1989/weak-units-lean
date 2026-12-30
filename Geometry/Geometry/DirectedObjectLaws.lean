module
public import Geometry.DirectedObjectAction

@[expose] public section

/-! # Pointwise inversion and the two actions on diagrams -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {K : SSet.{1}} {F G : Diag K X ⥤ Diag K Y} {α : F ⟶ G}
    {p : Δ[1] ⊗ X ⟶ Y}

theorem Moves.after (a : Moves p α) (j : Y ⟶ Z) (g : K ⟶ X) :
    Represents ((push K j).map (α.app (named g)))
      (directed (Δ[1] ◁ g ≫ p ≫ j)) := by
  rw [← Category.assoc,← directed_post]
  exact (a g).map _

theorem Moves.before (a : Moves p α) (i : Z ⟶ X) (g : K ⟶ Z) :
    Represents (α.app ((push K i).obj (named g)))
      (directed (Δ[1] ◁ g ≫ Δ[1] ◁ i ≫ p)) := by
  rw [push_named]
  exact a (g ≫ i)

theorem Moves.iso [Y.Quasicategory] (a : Moves p α) (g : K ⟶ X) :
    IsIso (α.app (named g)) ↔ Good (Δ[1] ◁ g ≫ p) :=
  (a g).isIso.trans (good_iff _).symm

theorem stationary_pre (f : X ⟶ Y) (g : K ⟶ X) :
    Represents (𝟙 ((push K f).obj (named g))) (directed (Δ[1] ◁ g ≫ Inv.stay X ≫ f)) := by
  rw [push_named]
  exact stationary (g ≫ f)

end
end WeakUnits.Geometry.Joyal.Flow
