module
public import WeakUnits.LabelledComposition

@[expose] public section

/-! # Identity paths over fixed object names in the recursively realized target -/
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

namespace LayerTest
variable (L : LayerTest U k)

open Joint (edge)
open Outer.Action (rel_of_equal marked_idempotent)
open Family.Mark (unitPath_of_same)

theorem at_entry (x y : A.X a) (v : Cells.Hom (atoms N) x y) :
    ((L.compare (bd x y)).val (theta n).pt).app (entry (down U) v) = edge L.label v :=
  congrArg (fun g : Mor (N.space (bd x y)) (restrict (site n) (L.homTarget (bd x y))) =>
    (g.val (theta n).pt).app (m := 0) v) (L.labelled (bd x y))

theorem represents : Joint.Represents L.label U := by
  intro a x
  let v := L.unit x
  let t := mul h v v
  have c := (L.unit_acts x).1 x v
  have s : (U a).has (0 : Fin (n+1)) (String.bead (N := N) (x := (theta n).pt) v) :=
    (L.marks a _).mpr ⟨x,v,L.unit_acts x,rfl⟩
  refine ⟨v,s,?_⟩
  let E := Boundary.closed (site (n+1)) (L.target a)
  have g : Boundary.Good E (Support.thetaSystem n).wreathSystem :=
    Boundary.good (L.complete a).fibrant _
  apply unitPath_of_same (E := E) (g.endpoints _)
  apply (marked_idempotent g (e := edge L.label v)
    ⟨(edge L.label t).val,Joint.triangle L.label v v,?_⟩).mp (L.upper _ s)
  apply rel_of_equal (u := edge L.label t) (v := edge L.label v)
  rw [← L.at_entry,← L.at_entry]
  exact congrArg ((L.compare (bd x x)).val (theta n).pt).components c

theorem stable_labels : stable U L.label :=
  Joint.step L.label L.complete L.valid L.dense L.represents L.inner_stable

include L

theorem correct : Correct U := (L.comparison_step L.stable_labels).1

theorem products : ProductCompatible U := (L.comparison_step L.stable_labels).2

end LayerTest

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
