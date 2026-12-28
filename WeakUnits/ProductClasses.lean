module
public import WeakUnits.ProductRecognition

@[expose] public section

/-! # The projections jointly detect equivalence of cells in an arbitrary product -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top)
open Labels (point inner room)
open Labels.Joint (individual)
open Recognition (Covers)
open Pasting (HEquiv)
open Assembly (binary_complete)
variable {U : Tower w S n} {V : Tower w T n} {Y : B → Pre (theta n)} {Z : C → Pre (theta n)}
    (f : FaceMap R S) (g : FaceMap R T)

open Coord

theorem presents (r : U.Recursive) (s : V.Recursive) :
    Assembly.RealizedFamily (product f g U V).obj.marks (label f g U.label V.label) :=
  (recognize f g r s).presents fun a => binary_complete (U.complete (f.map a)) (V.complete (g.map a))

theorem components (r : U.Recursive) (s : V.Recursive) (a : D)
    (x y : Obj (product f g U V).obj a) :
    Labels.ClassOf (product f g U V).obj.marks a x y ↔
      Labels.ClassOf U.marks (f.map a) (((product f g U V).fst.onNerve.atShape (theta n).pt).val a x)
        (((product f g U V).fst.onNerve.atShape (theta n).pt).val a y) ∧
      Labels.ClassOf V.marks (g.map a) (((product f g U V).snd.onNerve.atShape (theta n).pt).val a x)
        (((product f g U V).snd.onNerve.atShape (theta n).pt).val a y) :=
  (Recognition.classes (label f g U.label V.label) _ ((presents f g r s).1 a) x y).trans
    (pair_cls (K := (U.real (f.map a)).obj (theta n).pt) (L := (V.real (g.map a)).obj (theta n).pt))

theorem equivalent_pair (r : U.Recursive) (s : V.Recursive) (a : D)
    (x y : (product f g U V).obj.layer.X a) :
    equivalent (product f g U V).obj a x y ↔
      equivalent U (f.map a) ((head (product f g U V).fst).val a x)
        ((head (product f g U V).fst).val a y) ∧
      equivalent V (g.map a) ((head (product f g U V).snd).val a x)
        ((head (product f g U V).snd).val a y) := by
  rw [← classes (recursive f g r s),components f g r s,natural,natural,natural,natural]
  exact and_congr (classes r _ _ _) (classes s _ _ _)

end
end WeakUnits.Cells.Native.Tower.Tensor
