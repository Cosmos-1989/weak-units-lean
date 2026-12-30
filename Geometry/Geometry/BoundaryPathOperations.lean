module
public import Geometry.BoundaryPathAction

@[expose] public section

/-! # The same isomorphism intertwines all four operations on fixed-endpoint components -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched
open CategoryTheory Limits Opposite
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary
open WeakUnits.Geometry.Unital (StrictCat)
noncomputable section
variable {B : (strict 3).Obj} {T : Pre (theta 4)}
  (a b : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
  (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T)

open Prescribed (classify)
variable (e : Prescribed.OverLower a b) {i : Fin 4} {p q r : Ends B}

theorem along_operation (h : Ends.Product i p q r) (c : Parts a p) (d : Parts a q) :
    along a b e r (operation a f k h c d) =
      operation b f k h (along a b e p c) (along a b e q d) := by
  apply Eq.symm
  apply (operation_iff b f k _ _ _ _).mpr
  apply (diagram_product b f k i _ _ _).mpr
  have g := (diagram_product a f k i c d _).mp ((operation_iff a f k h c d _).mp rfl)
  have w := Globes.product_map (Nat.le_refl 4) i.isLt (transport a b f k e).hom g
  erw [action,action,action] at w
  exact w

/-- One choice of strict isomorphism and of all its maps on fibres, made
simultaneously for every parallel pair and every composition direction. -/
theorem invariant (u : Sites.component (transform a) = Sites.component (transform b)) :
    ∃ j : category a f k ≅ category b f k, OverSkeleton a b f k j ∧
      ∃ m : ∀ p : Ends B, Parts a p ≃ Parts b p,
        (∀ p c, (Globes.cells 4 4).map j.hom (fibre a f k p c).val =
          (fibre b f k p (m p c)).val) ∧
        ∀ {i : Fin 4} {p q r : Ends B} (h : Ends.Product i p q r) (c : Parts a p) (d : Parts a q),
          m r (operation a f k h c d) = operation b f k h (m p c) (m q d) := by
  obtain ⟨g⟩ := Prescribed.related a b f.injective (Sites.same.mp u)
  exact ⟨transport a b f k g,fixes a b f k g,along a b g,action a b f k g,
    fun h c d => along_operation a b f k g h c d⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
