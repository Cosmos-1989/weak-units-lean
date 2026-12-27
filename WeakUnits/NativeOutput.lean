module
public import WeakUnits.NativeSingleRow
public import WeakUnits.StableTransport

@[expose] public section

/-! # The hom labels of a strict nerve in the recursively completed target -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < directions} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj} {k : Nat}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

variable (h : d < directions)

variable {D : FamilyOf N} (w : Closed h D a)

variable {u : Chosen D a} (G : Output h w u)

theorem object_value (x : A.X a) :
    point G.label x = G.obj x := G.vertex (String.point N x)

theorem essential : Outer.DK.Dense (X := (table h w).target u) (C := theta n) (point G.label) := by
  rw [show point G.label = G.obj from funext (object_value h w G)]
  exact G.dense

def arrow (x y : A.X a) : Transform (realize (D (bd x y))) (room (bd x y) G.label) :=
  G.mapping (object_value h w G x) (object_value h w G y)

theorem arrow_equiv (x y : A.X a) : Pointwise (arrow h w G x y) :=
  G.equivalence (object_value h w G x) (object_value h w G y)

theorem agrees (x y : A.X a) :
    (insert (D (bd x y))).seq (Positive.arrow (site n) (arrow h w G x y)) =
      inner (bd x y) G.label := by
  apply Mor.ext
  intro t m v
  exact Subtype.ext (G.tracks (object_value h w G x) (object_value h w G y)
    t (String.bead (N := N) v) _ (bead_value h w (t := t) (x := x) (y := y) v m))

theorem mark (x : A.X a) (v : (atoms N).X (bd x x))
    (c : ((realize (D (bd x x))).obj (theta n).pt).cls (entry D v) =
      ((realize (D (bd x x))).obj (theta n).pt).cls (u x)) :
    Boundary.Marked ((table h w).target u) (0 : Fin (n+1))
      ((G.label.val (susp (theta n).pt)).app (m := 0) (String.bead (N := N) v)) :=
  G.marked _ (x := x) (entry D v) c (bead_value h w (t := (theta n).pt) v 0)

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
