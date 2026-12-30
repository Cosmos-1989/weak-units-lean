module
public import WeakUnits.HorizontalMarkingFunctor

@[expose] public section

/-! # Horizontal faces commute with every marked positive transformation -/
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
theorem face_value (X : Model (n+1)) (u : Face l m) (t : (theta n).Obj) (d : Nat)
    (x : (X.val.system.atShape (block m t)).X PUnit.unit) :
    ((face X u).map.val t).app (m := d) x =
      ((X.val.system.pull (uniform u.val ((theta n).unit t))
        (admissible u ((site n).unit t))).val PUnit.unit x) := by
  obtain ⟨V,r⟩ := X
  cases V
  rfl

theorem natural (f : Marking.Hom (Decoding.weakUnits X) (Decoding.weakUnits Y))
    (u : Face l m) :
    (pull f m).seq (face Y u) = (face X u).seq (pull f l) := by
  apply Marking.Hom.ext
  apply Mor.ext
  intro t d x
  have h := f.map.natural (n := d) (uniform u.val ((theta n).unit t))
    (admissible u ((site n).unit t)) x
  exact (face_value Y u t d ((f.map.val _).app (m := d) x)).trans
    (h.symm.trans (congrArg ((f.map.val (block l t)).app (m := d))
      (face_value X u t d x).symm))

theorem face_id (X : Model (n+1)) (m : Nat) :
    face X (ord.one m) = Marking.Hom.unit _ := by
  obtain ⟨V,r⟩ := X
  cases V with
  | step j L V =>
    exact congrArg (fun t => (Rows.split j V PUnit.unit m).seq
      (Marking.Hom.seq t (Rows.join j V PUnit.unit m))) (Rows.restrict_id (Rows.faces r PUnit.unit) m)

theorem face_comp (X : Model (n+1)) (u : Face l m) (v : Face m k) :
    (face X v).seq (face X u) = face X (ord.mul u v) := by
  obtain ⟨V,r⟩ := X
  cases V with
  | step j L V =>
    exact congrArg (fun t => (Rows.split j V PUnit.unit k).seq
      (Marking.Hom.seq t (Rows.join j V PUnit.unit l)))
        (Rows.restrict_comp (Rows.faces r PUnit.unit) u v)

end
end WeakUnits.Cells.Native.ModelFor.Horizontal
