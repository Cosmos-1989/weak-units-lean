module
public import WeakUnits.StrictActionHomotopy

@[expose] public section

variable {width : Nat}

/-! # The realized strict right action agrees with translation after projection -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

open Tower.Tensor

open Tower.Tensor (Binary Functorial functorial_iff)

open Realization (send Pointwise)
open Pasting (Homotopic HEquiv)
open Pasting.Translation (hold hold_apply hold_path IsPoint evaluate)
open Pasting.Coordinates (joint)
variable (r : U.Recursive) (D : Binary h U a) (t : Choice e U q) (y : A.X a)

theorem rho_span [UpToFour width] (z : (theta n).Obj) :
    Homotopic (((right_marked r ((diagram_iff r).mp D.toDiagram) t y).action ()).val z)
      ((((right_proj_marked (h := h) r t y).action ()).val z).thenMap (rho D q y z)) := by
  let P := product (homs y x) (root (d+1) width) U (point _ _ e)
  have b := zip_proj (l := root (d+1) width) (f := homs y x) (g := homs x x) P.fst (P.snd.seq t.map)
  have f := second_marked (homs y x) (root (d+1) width) r (resolution _ _ e).recursive
  have k := pair_right_marked (h := h) r t y
  have c := (diagram_iff r).mp D.toDiagram
  refine compare_span (Pasting.Translation.flip (D.comparison y x x z)) ((k.action ()).val z)
    (chosen_fixed h r t z ((f.action ()).val z)) ?_ ?_ ?_
  · have g := (Strict.Marked.action_comp k (D.snd y x x) ()).symm.trans
      ((same_action (k.comp (D.snd y x x)) (f.comp (t.selector r).marked) b.2 ()).trans
        (Strict.Marked.action_comp f (t.selector r).marked ()))
    exact congrArg (fun v => Transform.val v z) g
  · have g := (Strict.Marked.action_comp k (D.fst y x x) ()).symm.trans
      (same_action _ (right_proj_marked (h := h) r t y) b.1 ())
    exact congrArg (fun v => Transform.val v z) g
  have g := (Strict.Marked.action_comp k (D.out y x x) ()).symm.trans
    (same_action _ (right_marked r c t y) (right_factor t y) ())
  exact congrArg (fun v => Transform.val v z) g

end
end WeakUnits.Cells.Native.J
