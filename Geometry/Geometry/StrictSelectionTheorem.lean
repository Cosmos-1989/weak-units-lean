module
public import Geometry.SelectedComponentProducts
public import Geometry.GeometricRecognition
public import WeakUnits.Representation

@[expose] public section

/-! # Representation, with the ambient four-category and all products specified -/
namespace WeakUnits.Geometry.Sites.Skeleton.Selection
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower.Globes (Joins productAt TopCells forkShape forkLeg)
open StrictTower.Globes.Boundary (Realized)
open Rewriting.Construction (Representative)
open Prescribed (apex piece classify globe)
noncomputable section
variable {X : Pre (theta 4)} (U : Representative X)
    {i : Fin 4} {p q r : U.D.Frame}

open StrictTower.Globes.Selection (Embeds value)
open StrictTower.Globes (side)
open Cells.Native Theta.Positive

structure Selected (A : Realized U.D.nerve) : Prop where
  levels : Embeds U.D.read₀ A ∧ Embeds U.D.read₁ A ∧ Embeds U.D.read₂ A ∧
    Embeds U.D.read₃ A ∧ Embeds U.D.read₄ A
  cells : ∀ (p : U.D.Frame) (v : TopCells 4 A.obj),
    (∀ e, StrictTower.Globes.side 4 3 e A.obj v = value U.D.read₃ A p.wall (U.D.flank p e)) ↔
      ∃! x : U.model.four.X p, U.D.topValue A x = v
  products : ∀ {i : Fin 4} {p q : U.D.Frame} (x : U.model.four.X p)
      (y : U.model.four.X q) (z : TopCells 4 A.obj),
    productAt 4 4 i.val A.obj (U.D.topValue A x) (U.D.topValue A y) z ↔
      ∃ r, ∃ g : U.model.three.Join i p q r, U.D.topValue A (U.model.four.op g x y) = z
  components : ∃ φ : ∀ p, U.model.four.X p ≃ Parts U p,
    ∀ {i : Fin 4} {p q r} (g : U.model.three.Join i p q r) x y z,
      U.model.four.op g x y = z ↔
        Joins 4 4 i.val (Prescribed.nerve U.tower.map)
          (label U p (φ p x)) (label U q (φ q y)) (label U r (φ r z))

theorem selected (A : Realized U.D.nerve) : Selected U A where
  levels := U.D.levels A
  cells _ v := U.D.exactly A v
  products := fun {i _ _} x y z => U.D.closed_products A i x y z
  components := ⟨components U,fun g x y z => graph U g x y z⟩

/-- The source carrying the operations is the one whose recursive
realization is compared to the original target. -/
theorem theorem_1_1 (c : Outer.CompleteSegal X) (k : (topRim 3).ZeroFibres X) :
    let V := Representative.build c.fibrant k
    V.Represents c.complete ∧ V.labels.Covers ∧
      (∃ A : Realized V.D.nerve, Selected V A) ∧
      (FourNerve.tower V.model).Recursive ∧
      ∃ j : Transform ((FourNerve.tower V.model).real .unit) X, Realization.Pointwise j := by
  let V := Representative.build c.fibrant k
  let A := StrictTower.Globes.Boundary.realize V.D.nerve V.D.strict
  exact ⟨V.represents_target c.complete,V.covers,⟨A,selected V A⟩,
    (Globular.selected c k).property,Globular.selected_comparison c k⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Selection
