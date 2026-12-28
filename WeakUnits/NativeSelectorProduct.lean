module
public import WeakUnits.NativeSelector

@[expose] public section

/-! # Strict translation computes multiplication in the given cell layers -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {a : B}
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
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

open Theta.Positive.Selector

variable {P Q : Space (site n)} {M : Marking (globes n) P} {L : Marking (globes n) Q}
    {D : FamilyOf N} (w : Closed h D a)

theorem strict_value
    (f : Marking.Hom M (D (bd x y))) (g : Marking.Hom L (D (bd y z)))
    (v : (P.obj t).obj 0) (u : (Q.obj t).obj 0) :
    ((Selector.compose (table h w) x y z f g).map.val t).app (m := 0) (v,u) =
      Cells.times (N.atShape t) ⟨d,h⟩ rfl ((f.map.val t).app v) ((g.map.val t).app u) := by
  let b := binary (N := N) (x := x) (y := y) (z := z) (t := t)
    ((f.map.val t).app v) ((g.map.val t).app u)
  have e : ((liftPair (A := D) (q := pairAt A a) x y z f g).map.val t).app (m := 0) (v,u) =
      b := funext (Unital.Extension.Pin.pair_cases rfl rfl)
  exact (congrArg (fun s => reduce h MarkedTable.across _ ((site n).unit t)
    (MarkedTable.triple x y z) s 0) e).trans
      (read_bin h (N := N) (x := x) (y := y) (z := z) (t := t) _ _)

theorem strict_left (f : Marking.Hom M (D (bd x x))) (v : (P.obj t).obj 0)
    (q : Cells.Hom (N.atShape t) x y) :
    ((leftAction (table h w) x y f).map.val t).app (m := 0) (v,q) =
      Cells.times (N.atShape t) ⟨d,h⟩ rfl ((f.map.val t).app v) q :=
  strict_value (x := x) (y := x) (z := y) w f (Marking.Hom.unit _) v q

theorem strict_right (f : Marking.Hom M (D (bd x x))) (v : (P.obj t).obj 0)
    (q : Cells.Hom (N.atShape t) y x) :
    ((rightAction (table h w) y x f).map.val t).app (m := 0) (q,v) =
      Cells.times (N.atShape t) ⟨d,h⟩ rfl q ((f.map.val t).app v) :=
  strict_value (x := y) (y := x) (z := x) w (Marking.Hom.unit _) f q v

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
