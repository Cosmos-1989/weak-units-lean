module
public import WeakUnits.PairedCellsAct
public import WeakUnits.TowerProductStrings

@[expose] public section

/-! # Compatibility of the product inverse with vertices and globular beads -/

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

variable {A : Layer S} {L : Layer T} {h : d < w}
    {U : Tower w A.next n} {V : Tower w L.next n}
    {f : FaceMap R S} {g : FaceMap R T} {a : D}
open Coord
local notation "P" => Step.next (first f g A L)
local notation "Q" => Step.next (second f g A L)

theorem merge_of_project {S : Signature B d w} {T : Signature C d w}
    (f : FaceMap R S) (g : FaceMap R T) (U : Tower w S n) (V : Tower w T n)
    {t : (theta n).Obj} (z : ((product f g U V).obj.system.atShape t).X a)
    {x : (U.system.atShape t).X (f.map a)} {y : (V.system.atShape t).X (g.map a)}
    (e : project f g U V t a z = (x,y)) :
    merge f g U V t a x y = z := by
  have k := merge_project f g U V t a z
  rw [e] at k
  exact k

theorem merge_name {S : Signature B d w} {T : Signature C d w}
    (f : FaceMap R S) (g : FaceMap R T) (U : Tower w S n) (V : Tower w T n) (a : D)
    (x : U.layer.X (f.map a)) (y : V.layer.X (g.map a)) :
    merge f g U V (theta n).pt a (name U x) (name V y) =
      name (product f g U V).obj (combine f g U V a x y) := by
  apply merge_of_project
  unfold project
  rw [natural,natural,(projections f g a x y).1,(projections f g a x y).2]

theorem merge_bead {t : (theta n).Obj} (x y : (pair f g A L).X a)
    (u : (U.system.atShape t).X (bd x.1 y.1)) (v : (V.system.atShape t).X (bd x.2 y.2)) :
    merge f g (step h A U) (step h L V) (susp t) a
      (String.bead (N := U.system) u) (String.bead (N := V.system) v) =
    String.bead (N := (product P Q U V).obj.system) (b := bd x y)
      (merge P Q U V t (bd x y) u v) := by
  apply merge_of_project
  let W := product P Q U V
  let z := merge P Q U V t (bd x y) u v
  have e := project_merge P Q U V t (bd x y) u v
  exact Prod.ext
    ((String.bead_map (p := first f g A L) (x := t) (b := bd x y) W.fst.onNerve z).trans
      (congrArg (String.bead (N := U.system) (x := t) (b := bd x.1 y.1)) (congrArg Prod.fst e)))
    ((String.bead_map (p := second f g A L) (x := t) (b := bd x y) W.snd.onNerve z).trans
      (congrArg (String.bead (N := V.system) (x := t) (b := bd x.2 y.2)) (congrArg Prod.snd e)))

end
end WeakUnits.Cells.Native.Tower.Tensor
