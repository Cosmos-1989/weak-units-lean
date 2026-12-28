module
public import WeakUnits.FiniteTowerDK
public import WeakUnits.NativeTruncation

@[expose] public section

/-! # Objects, underlying vertices and maps in every finite tower -/

namespace WeakUnits.Cells.Native.Tower.Coord
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf ClassOf Related atoms down)
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {a : B}

def head {f : FaceMap S T} {U : Tower w S n} {V : Tower w T n} (p : Strict f U V) :
    Step f U.layer V.layer := by
  cases p with
  | last r => exact r
  | step r _ => exact r

abbrev Obj (U : Tower w S n) (a : B) := (U.system.atShape (theta n).pt).X a

def name (U : Tower w S n) (x : U.layer.X a) : Obj U a := by
  clear T C
  cases U with
  | last => exact x
  | step _ _ R => exact String.point R.system x

def read (U : Tower w S n) (x : Obj U a) : U.layer.X a := by
  clear T C
  cases U with
  | last => exact x
  | step _ _ R => exact x.node 0 (Nat.le_refl _)

variable {U : Tower w S n} {V : Tower w T n} {f : FaceMap S T}

theorem read_name (x : U.layer.X a) : read U (name U x) = x := by cases U <;> rfl

theorem name_read (x : Obj U a) : name U (read U x) = x := by
  cases U with
  | last => rfl
  | step => exact String.point_empty x

theorem natural (p : Strict f U V) (x : U.layer.X a) :
    (p.onNerve.atShape (theta n).pt).val a (name U x) = name V ((head p).val a x) := by
  cases p with
  | last => rfl
  | step t q => exact String.point_map (p := t) q.onNerve x

end
end WeakUnits.Cells.Native.Tower.Coord
