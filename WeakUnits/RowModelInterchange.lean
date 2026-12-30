module
public import WeakUnits.HorizontalIdentities

@[expose] public section

/-! # Strict functoriality of all outer levels in the original model -/
namespace WeakUnits.Cells.Native.ModelFor.Horizontal
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
open Rect (block uniform)
open Rect.Prolong.Tables (Face)
open Row (ord along horizontal)
open Labels.Arrays (admissible)
noncomputable section
variable {n l m k : Nat} {P Q R : Space (site (n+1))}
    {A : Marking (globes (n+1)) P} {B : Marking (globes (n+1)) Q}
    {C : Marking (globes (n+1)) R} {X Y Z : Model (n+1)}
abbrev atLevel (X : Model (n+1)) (m : Nat) := (diagram X m).obj

def action (p : Arrow X Y) (m : Nat) : Arrow (atLevel X m) (atLevel Y m) :=
  map (diagram X m) (diagram Y m) (pull (Decoding.marked p) m)

def alongFace (X : Model (n+1)) (u : Face l m) : Arrow (atLevel X m) (atLevel X l) :=
  map (diagram X m) (diagram X l) (face X u)

theorem action_id (X : Model (n+1)) (m : Nat) :
    action (Globular.Arrow.id X) m = Globular.Arrow.id (atLevel X m) := by
  have e : Decoding.marked (Globular.Arrow.id X) = Marking.Hom.unit _ := by
    apply Marking.Hom.ext
    change (Globular.Arrow.id X).read.onNerve.mor PUnit.unit = _
    rw [Globular.Arrow.read_id]
    exact Mor.ext fun t _ v => Tower.Strict.app_id X.val t _ v
  unfold action
  rw [e,pull_id,map_id]

theorem action_comp (p : Arrow X Y) (q : Arrow Y Z) (m : Nat) :
    (action p m).seq (action q m) = action (p.seq q) m := by
  unfold action
  rw [map_comp,marked_seq,pull_comp]

theorem id_face (X : Model (n+1)) (m : Nat) :
    alongFace X (ord.one m) = Globular.Arrow.id (atLevel X m) := by
  unfold alongFace
  rw [face_id,map_id]

theorem comp_face (X : Model (n+1)) (u : Face l m) (v : Face m k) :
    (alongFace X v).seq (alongFace X u) = alongFace X (ord.mul u v) := by
  unfold alongFace
  rw [map_comp,face_comp]

theorem interchange (p : Arrow X Y) (u : Face l m) :
    (action p m).seq (alongFace Y u) = (alongFace X u).seq (action p l) := by
  unfold action alongFace
  rw [map_comp,map_comp,natural]

end
end WeakUnits.Cells.Native.ModelFor.Horizontal
