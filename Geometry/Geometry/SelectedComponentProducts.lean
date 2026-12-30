module
public import Geometry.IntrinsicComponentOperations
public import WeakUnits.SelectionInStrictFour
public import WeakUnits.GlobeCoverage

@[expose] public section

/-! # The actual selected four-cells and their products in the pullback -/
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

abbrev Parts (p : U.D.Frame) := π₀ (piece U.tower.map (U.pair p))

def components (p : U.D.Frame) : U.model.four.X p ≃ Parts U p :=
  let e : U.model.four.X p ≃ (U.Fibre p).components :=
    ⟨U.component p,U.realize p,U.realize_component p,U.component_realize p⟩
  e.trans (Small.components (piece U.tower.map (U.pair p)))

def label (p : U.D.Frame) (c : Parts U p) :=
  (classify U.tower.map (U.pair p) c).val

theorem label_value (p : U.D.Frame) (x : U.model.four.X p) :
    label U p (components U p x) =
      (Prescribed.onComponents U.tower.map).to.app (x := disk 4 4) (U.D.tile x) := by
  let e := Small.components (piece U.tower.map (U.pair p))
  have t := U.computes p (U.component p x)
  rw [U.realize_component] at t
  change (Prescribed.onComponents U.tower.map).to.app
    (x := disk 4 4) (TopPair.realize U.tower.map (U.pair p)
      (e.symm (e (U.component p x)))).val = _
  erw [e.symm_apply_apply (U.component p x),← t]
  rfl

theorem graph (g : U.model.three.Join i p q r)
    (x : U.model.four.X p) (y : U.model.four.X q) (z : U.model.four.X r) :
    U.model.four.op g x y = z ↔
      Joins 4 4 i.val (Prescribed.nerve U.tower.map)
        (label U p (components U p x)) (label U q (components U q y))
        (label U r (components U r z)) := by
  rw [label_value,label_value,label_value]
  refine (U.D.selected_iff g x y z).trans ?_
  let e := Prescribed.onComponents U.tower.map
  refine ⟨fun h => h.map e.to,fun h => ?_⟩
  have t := h.map e.inv
  erw [e.left,e.left,e.left] at t
  exact t

def product (g : U.model.three.Join i p q r) (x : Parts U p) (y : Parts U q) : Parts U r :=
  components U r (U.model.four.op g ((components U p).symm x) ((components U q).symm y))

theorem product_iff (g : U.model.three.Join i p q r) (x : Parts U p) (y : Parts U q)
    (z : Parts U r) :
    product U g x y = z ↔
      Joins 4 4 i.val (Prescribed.nerve U.tower.map) (label U p x) (label U q y) (label U r z) := by
  rw [product,← Equiv.eq_symm_apply,graph]
  simp only [Equiv.apply_symm_apply]

end
end WeakUnits.Geometry.Sites.Skeleton.Selection
