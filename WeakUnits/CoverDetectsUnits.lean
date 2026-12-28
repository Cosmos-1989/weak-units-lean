module
public import WeakUnits.TowerCovers

@[expose] public section

/-! # Detection of equivalence and all unit cells by strict covers -/

namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Labels.Joint (individual Dense)
open Recognition (Covers)
open Coord
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n}

variable {p : Strict f X Y}

def FibreCover.atHead (s : FibreCover p) : f.Cover Y.layer where
  src := X.layer
  val := (head p).val
  mult := (head p).mult
  onto := s.surj

theorem FibreCover.detects (s : FibreCover p) :
    s.atHead.Detects (equivalent X) (equivalent Y) := by
  induction p with
  | last m => exact fun a x y => ⟨congrArg (m.val a),fun e => (s a).1 e⟩
  | @step B C d n S T f h A L U V m q ih =>
    exact FaceMap.Cover.descend ⟨d,h⟩ rfl s.atHead (FibreCover.atHead s.2) (ih s.2)

theorem FibreCover.unit {h : d < w} {A : Layer S} {L : Layer T} {m : Step f A L}
    {U : Tower w A.next n} {V : Tower w L.next n} {q : Strict m.next U V}
    (s : FibreCover (Strict.step (h := h) m q)) {a} {x : A.X a} (u : Cells.Hom U.layer x x) :
    UnitCell h U u ↔ UnitCell h V (x := m.val a x) ((head q).val _ u) :=
  FaceMap.Cover.acts ⟨d,h⟩ rfl s.atHead (FibreCover.atHead s.2) (FibreCover.detects s.2) x u

theorem FibreCover.preserves (s : FibreCover p) : p.preservesCells := by
  induction p with
  | last => trivial
  | step m q ih => exact ⟨fun _ _ x => (s.unit x).mp,ih s.2⟩

theorem FibreCover.marked (s : FibreCover p) (r : X.Recursive) (v : Y.Recursive) :
    Marked p := (marked_cells r v p).mpr s.preserves

end
end WeakUnits.Cells.Native.Tower.Strict
