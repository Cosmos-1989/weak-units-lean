module
public import WeakUnits.RowModelMarkings

@[expose] public section

/-! # The positive nerve of the lower model is the marked horizontal slice, with its face action -/
namespace WeakUnits.Cells.Native.ModelFor.Rows
open Theta Theta.Site Theta.Positive
open Rect (block uniform)
open Rect.Prolong.Tables (entry flags MarkedTable Names Face sub)
open Row (ord horizontal)
open Labels.Arrays (pairAt names pack Content table factor reduce_inner admissible)
open Disks (globes)
noncomputable section
variable {B : Type} {n d w l m : Nat} {S : Signature B d w} {L : Layer S}
    {V : Tower w L.next n} {j : d < w} (r : (Tower.step j L V).Recursive)
    (b : d+1+n ≤ w) (a : B) {s t : (theta n).Obj}
def horizontalModel (m : Nat) : ModelFor (columns j V a m) :=
  (level r b a m).change (join j V a m) (split j V a m)
    (Marking.Hom.ext (Mor.ext fun _ _ _ => rfl)) (Marking.Hom.ext (Mor.ext fun _ _ _ => rfl))

def onSlice (u : Face l m) : Marking.Hom (columns j V a m) (columns j V a l) :=
  (split j V a m).seq ((restrict (faces r a) u).seq (join j V a l))

theorem onSlice_value (u : Face l m) (x : strings V a m t) :
    ((onSlice r a u).map.val t).app (m := 0) x =
      x.along j (uniform u.val ((theta n).unit t)) (admissible u ((site n).unit t)) := rfl

theorem commute (u : Face l m) :
    (Decoding.marked (face (faces r a) (lower r b) u)).seq (horizontalModel r b a l).encode =
      (horizontalModel r b a m).encode.seq (onSlice r a u) :=
  congrArg (fun f => Marking.Hom.seq f (join j V a l))
    (map_square (level r b a m) (level r b a l) (restrict (faces r a) u))

theorem simultaneous (u : Face l m) (g : (theta n).hom s t) (p : (site n).has g)
    (x : (((level r b a m).obj.val.system.atShape t).X PUnit.unit)) :
    ((outer j V a l).act g p).app (m := 0)
        (((horizontalModel r b a l).encode.map.val t).app
          ((((face (faces r a) (lower r b) u).read.onNerve.atShape t).val PUnit.unit x))) =
      String.along j (uniform u.val g) (admissible u p)
        (((horizontalModel r b a m).encode.map.val t).app (m := 0) x) := by
  have e := congrArg (fun f : Marking.Hom (Decoding.weakUnits (level r b a m).obj) (columns j V a l) =>
    ((outer j V a l).act g p).app (m := 0) ((f.map.val t).app x)) (commute r b a u)
  let z := ((horizontalModel r b a m).encode.map.val t).app (m := 0) x
  refine e.trans ?_
  have d := (join j V a l).map.natural (n := 0) g p
    (((restrict (faces r a) u).map.val t).app (coordinates a (m := m) (V := V) (t := t) z))
  exact d.symm.trans (congrArg (stringOf a (V := V) (t := s) (m := l))
    (operator r a u g p z))

end
end WeakUnits.Cells.Native.ModelFor.Rows
