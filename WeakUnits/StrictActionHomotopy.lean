module
public import WeakUnits.SelectorConstant

@[expose] public section

variable {width : Nat}

/-! # The realized strict left action is the projection followed by translation, up to homotopy -/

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

theorem compare_span {K J X Y Z : Pasting.Simp} {f : Pasting.Map X Y}
    {g : Pasting.Map X Z} (k : HEquiv (joint f g)) (s : Pasting.Map K X)
    {l : Pasting.Map K J} {m : Pasting.Map J Y} {u : Y.obj 0}
    (c : Homotopic (l.thenMap m) (hold K u))
    {j : Pasting.Map K Z} {w : Pasting.Map X Z} {v : Pasting.Map K Z}
    (a : s.thenMap f = l.thenMap m) (b : s.thenMap g = j) (o : s.thenMap w = v) :
    Homotopic v (j.thenMap ((evaluate k u).thenMap w)) := by
  subst j v
  exact (Pasting.Translation.compare k s (a.symm ▸ c)).post w

include r in
theorem left_proj_marked :
    (leftSpan h t y).projection.Marked :=
  second_marked (root (d+1) width) (homs x y) (resolution _ _ e).recursive r

include r in
theorem right_proj_marked :
    (rightSpan h t y).projection.Marked :=
  first_marked (homs y x) (root (d+1) width) r (resolution _ _ e).recursive

theorem lambda_span [UpToFour width] (z : (theta n).Obj) :
    Homotopic (((left_marked r ((diagram_iff r).mp D.toDiagram) t y).action ()).val z)
      ((((left_proj_marked (h := h) r t y).action ()).val z).thenMap (lambda D q y z)) := by
  let P := product (root (d+1) width) (homs x y) (point _ _ e) U
  have b := zip_proj (l := root (d+1) width) (f := homs x x) (g := homs x y) (P.fst.seq t.map) P.snd
  have f := first_marked (root (d+1) width) (homs x y) (resolution _ _ e).recursive r
  have k := pair_left_marked (h := h) r t y
  have c := (diagram_iff r).mp D.toDiagram
  refine compare_span (D.comparison x x y z) ((k.action ()).val z)
    (chosen_fixed h r t z ((f.action ()).val z)) ?_ ?_ ?_
  · have g := (Strict.Marked.action_comp k (D.fst x x y) ()).symm.trans
      ((same_action (k.comp (D.fst x x y)) (f.comp (t.selector r).marked) b.1 ()).trans
        (Strict.Marked.action_comp f (t.selector r).marked ()))
    exact congrArg (fun v => Transform.val v z) g
  · have g := (Strict.Marked.action_comp k (D.snd x x y) ()).symm.trans
      (same_action _ (left_proj_marked (h := h) r t y) b.2 ())
    exact congrArg (fun v => Transform.val v z) g
  have g := (Strict.Marked.action_comp k (D.out x x y) ()).symm.trans
    (same_action _ (left_marked r c t y) (left_factor t y) ())
  exact congrArg (fun v => Transform.val v z) g

end
end WeakUnits.Cells.Native.J
