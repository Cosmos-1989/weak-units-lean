module
public import WeakUnits.TranslationNerves
public import WeakUnits.FunctorialMaps
public import WeakUnits.UnitPairing

@[expose] public section

variable {width : Nat}

/-! # Each arrow in each displayed composite in Proposition 14.2 is a morphism -/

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

theorem pair_left_marked (r : U.Recursive) (t : Choice e U q) (y : A.X a) :
    (leftPair (h := h) t y).Marked := by
  have l := (resolution _ _ e).recursive
  exact zip_marked (l := root (d+1) width) (f := homs x x) (g := homs x y)
    (recursive (root (d+1) width) (homs x y) l r) r r
    ((first_marked _ _ l r).comp (t.selector r).marked)
    (second_marked _ _ l r)

theorem pair_right_marked (r : U.Recursive) (t : Choice e U q) (y : A.X a) :
    (rightPair (h := h) t y).Marked := by
  have l := (resolution _ _ e).recursive
  exact zip_marked (l := root (d+1) width) (f := homs y x) (g := homs x x)
    (recursive (homs y x) (root (d+1) width) r l) r r
    (first_marked _ _ r l)
    ((second_marked _ _ r l).comp (t.selector r).marked)

theorem left_map (r : Functorial U) (D : Binary h U a) (t : Choice e U q) (y : A.X a) :
    Tower.Tensor.Preserves ((leftPair (h := h) t y).seq (comp h U x x y)) := by
  have k := (functorial_iff U).mp r
  apply (morphism _ r _).mpr
  · exact (pair_left_marked k t y).comp (D.out x x y)
  exact (functorial_iff _).mpr
    (recursive (root (d+1) width) (homs x y) (resolution _ _ e).recursive k)

theorem right_map (r : Functorial U) (D : Binary h U a) (t : Choice e U q) (y : A.X a) :
    Tower.Tensor.Preserves ((rightPair (h := h) t y).seq (comp h U y x x)) := by
  have k := (functorial_iff U).mp r
  apply (morphism _ r _).mpr
  · exact (pair_right_marked k t y).comp (D.out y x x)
  exact (functorial_iff _).mpr
    (recursive (homs y x) (root (d+1) width) k (resolution _ _ e).recursive)

end
end WeakUnits.Cells.Native.J
