module
public import WeakUnits.StrictDiscreteCells

@[expose] public section

/-! # Reading generators before and after the dimension restrictions -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting (Axis)
variable {a b c : (cells 3 3).obj P.T}

open Rewriting (FreeTower)
variable (W : FreeTower)

theorem unrestricted₃ (x : W.Arrow₃) :
    W.read₃ x = W.spaceIso.target.to.app (x := disk₃) x := by
  let y := W.spaceIso.target.to.app (x := disk₃) x
  let e := Reduction.restricted (Reduction.inclusion 3) W.model.nerve₃
  have h : e.to.app (x := (topGlobe 3).obj) y = y :=
    (congrArg (fun f => W.model.nerve₃.res f y) disk₃_counit).trans (W.model.nerve₃.ident _)
  exact (congrArg (fun v => e.inv.app (x := (topGlobe 3).obj) v) h.symm).trans (e.left _)

theorem unrestricted₂ (x : W.Arrow₂) :
    W.read₂ x = W.planeIso.target.to.app (x := disk₂) x := by
  let y := W.planeIso.target.to.app (x := disk₂) x
  let e := Reduction.restricted (Reduction.inclusion 3)
    (W.model.nerve₂.pull (Reduction.top 2).r)
  let d := Reduction.restricted (Reduction.inclusion 2) W.model.nerve₂
  let z := (Reduction.top 2).i.obj (topGlobe 2).obj
  have h : e.to.app (x := z) y = y :=
    (congrArg (fun f => W.model.nerve₂.res f y) disk₂_counit).trans (W.model.nerve₂.ident _)
  have t : (Reduction.top 2).counit (topGlobe 2).obj =
      (theta 2).unit (topGlobe 2).obj := by
    refine Hom.ext rfl (fun i j _ k => ?_)
    obtain rfl := cross_id k
    exact Hom.ext rfl (fun _ _ _ _ => rfl)
  have l : d.to.app (x := (topGlobe 2).obj) y = y :=
    (congrArg (fun f => W.model.nerve₂.res f y) t).trans (W.model.nerve₂.ident _)
  have v := (congrArg (fun w => e.inv.app (x := z) w) h.symm).trans (e.left _)
  exact (congrArg (fun w => d.inv.app (x := (topGlobe 2).obj) w) (v.trans l.symm)).trans (d.left _)

theorem actual_box (i : P.I) : P.planar (P.s i) = P.C.letter₂ i :=
  (P.partitions.present₂.generator i).trans (P.C.nerve₂.ident _)

theorem actual_cube (z : P.J) : P.spatial (P.u z) = P.C.letter₃ z :=
  (P.partitions.present₃.generator z).trans (P.C.nerve₃.ident _)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
