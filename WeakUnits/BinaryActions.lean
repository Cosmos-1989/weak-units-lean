module
public import WeakUnits.BinaryCriterion

@[expose] public section

variable {width : Nat}

/-! # Whiskering with a strict map and its action on each hom -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < width}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}

namespace Binary
variable {f : FaceMap T S} {i : Fin width} {z : B} {p : Step f A' A}
    {L : System S (site n)} {P : System T (site n)}

def right (j : S.P i a (f.map b) z) (m : Map f P L) : Op L a P b L z :=
  fun t x y => (L.atShape t).op j x ((m.atShape t).val b y)

def left (j : S.P i (f.map b) a z) (m : Map f P L) : Op P b L a L z :=
  fun t y x => (L.atShape t).op j ((m.atShape t).val b y) x

def rightRules (h : d < width) (j : S.P i a (f.map b) z) (m : Map p.next N' N) :
    Rules (n := n) (right (n := n+1) j (String.extendMap m h)) where
  obj x y := A.op j x (p.val b y)
  hom x x' y y' := right (low j x x' (p.val b y) (p.val b y')) (b := bd y y') m
  atObj _ _ := String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)
  atEdge _ _ y y' t u v :=
    (congrArg (String.mul j (String.bead (N := N) (x := t) u))
      (String.bead_map m (x := t) (b := bd y y') v)).trans (String.bead_mul j _ _)

def leftRules (h : d < width) (j : S.P i (f.map b) a z) (m : Map p.next N' N) :
    Rules (n := n) (left (n := n+1) j (String.extendMap m h)) where
  obj y x := A.op j (p.val b y) x
  hom y y' x x' := left (low j (p.val b y) (p.val b y') x x') (b := bd y y') m
  atObj _ _ := String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)
  atEdge y y' _ _ t v u :=
    (congrArg (fun w => String.mul j w (String.bead (N := N) (x := t) u))
      (String.bead_map m (x := t) (b := bd y y') v)).trans (String.bead_mul j _ _)

end Binary

end Native.Labels
end
end WeakUnits.Cells
