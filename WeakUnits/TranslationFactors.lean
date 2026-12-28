module
public import WeakUnits.HomComposition
public import WeakUnits.TranslationCriterion

@[expose] public section

variable {width : Nat}

/-! # Strict translations factor through the composition functor -/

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

def leftPair (t : Choice e U q) (y : A.X a) :
    Strict (root (d+1) width) (leftSpan h t y).dom (product (homs x x) (homs x y) U U).obj :=
  let p := product (root (d+1) width) (homs x y) (point _ _ e) U
  zip (l := root (d+1) width) (f := homs x x) (g := homs x y) (p.fst.seq t.map) p.snd

theorem left_factor (t : Choice e U q) (y : A.X a) :
    (leftPair (h := h) t y).seq (comp h U x x y) = (leftSpan h t y).action :=
  factor (law h x x y) (root (d+1) width)
    ((product (root (d+1) width) (homs x y) (point _ _ e) U).fst.seq t.map) (product (root (d+1) width) (homs x y) (point _ _ e) U).snd

def rightPair (t : Choice e U q) (y : A.X a) :
    Strict (root (d+1) width) (rightSpan h t y).dom (product (homs y x) (homs x x) U U).obj :=
  let p := product (homs y x) (root (d+1) width) U (point _ _ e)
  zip (l := root (d+1) width) (f := homs y x) (g := homs x x) p.fst (p.snd.seq t.map)

theorem right_factor (t : Choice e U q) (y : A.X a) :
    (rightPair (h := h) t y).seq (comp h U y x x) = (rightSpan h t y).action :=
  factor (law h y x x) (root (d+1) width)
    (product (homs y x) (root (d+1) width) U (point _ _ e)).fst ((product (homs y x) (root (d+1) width) U (point _ _ e)).snd.seq t.map)

end
end WeakUnits.Cells.Native.J
