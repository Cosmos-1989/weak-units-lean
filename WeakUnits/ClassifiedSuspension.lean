module
public import WeakUnits.ClassifiedParallel

@[expose] public section

/-! # Suspending a prescribed pair inside a fixed hom object -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}
open Strings Collapse.Wreath
open Outer (ob)
open Outer.Action (hom atPair)
variable {X Y : Pre (theta n)} {z w : (theta n).Obj}
variable {T : Pre (theta (n+1))} {a b : (ob (C := theta n) T).obj 0}

def bottom (T : Pre (theta (n+1))) (a b : (ob (C := theta n) T).obj 0) :
    SimpIso ((hom T a b).obj (theta n).pt)
      (fibre (pair (Disks.start n).faces T) (a,b)).toSimp where
  to := ⟨fun t => ⟨t.val,Prod.ext t.property.1 t.property.2⟩,fun _ _ => rfl⟩
  inv := ⟨fun t => ⟨t.val,congrArg Prod.fst t.property,congrArg Prod.snd t.property⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

variable (d : Disks.Pair n) (e : Bool → ((hom T a b).obj d.low).obj 0)

abbrev outside := (fibre (pair (Disks.step d).faces T) ((e false).val,(e true).val)).toSimp
abbrev inside := (fibre (pair d.faces (hom T a b)) (e false,e true)).toSimp

theorem fits (t : (outside d e).obj m) : (atPair T a b d.high).has t.val := by
  have v : (T.act (up (d.faces.face false))).app t.val =
      (T.obj (susp d.low)).constant (e false).val m := congrArg Prod.fst t.property
  have g := (((hom T a b).obj d.low).constant (e false) m).property
  exact ⟨(src_res (K := T.level m) (d.faces.face false) t.val).symm.trans
      ((congrArg (Outer.Action.srcMap T d.low).app v).trans g.1),
    (dst_res (K := T.level m) (d.faces.face false) t.val).symm.trans
      ((congrArg (Outer.Action.dstMap T d.low).app v).trans g.2)⟩

def suspended : SimpIso (inside d e) (outside d e) where
  to := {
    app := fun t => ⟨t.val.val,Prod.ext
      (congrArg Subtype.val (congrArg Prod.fst t.property))
      (congrArg Subtype.val (congrArg Prod.snd t.property))⟩
    natural := fun _ _ => rfl }
  inv := {
    app := fun t => ⟨⟨t.val,fits d e t⟩,Prod.ext
      (Subtype.ext (congrArg Prod.fst t.property)) (Subtype.ext (congrArg Prod.snd t.property))⟩
    natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

theorem raise {l : I → ((hom T a b).obj d.high).obj 0} (c : onPair s d.faces (hom T a b) e l) :
    onPair s (Disks.step d).faces T (fun i => (e i).val) (fun i => (l i).val) :=
  c.send (HEquiv.of_iso (suspended d e)) (fun _ => rfl)

end Classified

end
end WeakUnits.Theta.Indexed
