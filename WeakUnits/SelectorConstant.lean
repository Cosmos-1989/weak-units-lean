module
public import WeakUnits.StrictSelectorCriterion
public import WeakUnits.CancellationByUnits

@[expose] public section

variable {width : Nat}

/-! # The selected coordinate is homotopic to the fixed input over every simplex -/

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

theorem fixed_point {K J L : Pasting.Simp} (j : Pasting.Map K J) (m : Pasting.Map J L)
    (u : L.obj 0) (v : J.obj 0) (a : IsPoint J) (b : L.cls (m.app v) = L.cls u) :
    Homotopic (j.thenMap m) (hold K u) := by
  have c := (a.hom v j).post m
  rw [hold_apply] at c
  exact c.trans (hold_path K b)

theorem chosen_fixed (h : d < width) (r : U.Recursive) (t : Choice e U q) (z : (theta n).Obj)
    {K : Pasting.Simp} (j : Pasting.Map K (((point _ _ e).real ()).obj z)) :
    Homotopic (j.thenMap (((t.selector r).marked.action ()).val z)) (hold K (visit q z)) := by
  have l := (picks (h := h) (t.selector r)).selected
  have c := Theta.Positive.Selector.selected (t.selector r).markedMap l z
  exact fixed_point j _ _ _ ((good (h := h) (x := x) r e).1 z) c

section
variable {F : FaceMap S T} {X : Tower width S n} {Y : Tower width T n}
    {p l : Strict F X Y}

theorem same_action (a : p.Marked) (b : l.Marked) (g : p = l) (i : B) :
    a.action i = b.action i := by subst l; rfl
end

end
end WeakUnits.Cells.Native.J
