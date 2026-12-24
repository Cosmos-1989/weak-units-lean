module
public import WeakUnits.RowFocus

@[expose] public section

/-! # Splitting a row and identifying the new coordinate in a labelled string -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}

variable {P Q R : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

open Insertion
open Interval
variable {i : Fin P.outer.len} {k : Nat} {W : Weight G} {b : Bool}

abbrev longer (P : Profile 1) : Profile 1 :=
  (Profile.disk 0).copies (P.outer.len+1) (Nat.zero_lt_succ _)

abbrev Broadened (G : U.Ends → Type) (P : Profile 1) := Strip G (longer P).shape

namespace Insert
variable {v w : Broadened G P}

abbrev erase (i : Fin P.outer.len) (v : Broadened G P) : Strip G P.shape :=
  merge (N := last G) (X := P.outer) (by decide) i v

def expand (i : Fin P.outer.len) (v : Broadened G P) :
    Refines P (longer P) (erase i v) v :=
  ⟨skipAt i,skip_strict i,skip_active i,rfl⟩

abbrev pos (i : Fin P.outer.len) (v : Broadened G P) :=
  level v (i.val+1) (Nat.le_succ_of_le i.isLt)

theorem left_coord (i : Fin P.outer.len) (v : Broadened G P) :
    pos i v = level (erase i v) i.val (Nat.le_of_lt i.isLt) + area (boxes v (front i)) := by
  have a := (expand i v).coordinate i.val (Nat.le_of_lt i.isLt)
  have b : (expand i v).arrow.atV i.val (Nat.le_of_lt i.isLt) = i.val :=
    ite_eq_left (Nat.le_refl _)
  have c := a.trans (by_index v (c := Nat.le_of_lt (front i).isLt) b)
  exact (row_level v (front i)).trans (congrArg (· + _) c.symm)

theorem crosses (i : Fin P.outer.len) (v : Broadened G P) :
    Crosses (erase i v) i (pos i v) := by
  constructor
  · rw [left_coord]
    exact Nat.lt_add_of_pos_right (area_pos _)
  have a := (expand i v).coordinate (i.val+1) i.isLt
  have b : (expand i v).arrow.atV (i.val+1) i.isLt = i.val+2 :=
    ite_eq_right (Nat.not_succ_le_self _)
  rw [a]
  exact level_strict v (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) b.symm)

theorem halves (i : Fin P.outer.len) (v : Broadened G P) :
    Vt (boxes v (front i)) (boxes v (back i)) (boxes (erase i v) i) :=
  join_parts (N := last G) (X := P.outer) (i := i) (by decide) v

theorem same (h : erase i v = erase i w) (a : boxes v (front i) = boxes w (front i))
    (c : boxes v (back i) = boxes w (back i)) : v = w :=
  same_split (N := last G) (X := P.outer) (i := i) (h := by decide) h a c

end Insert

end Band

end
end WeakUnits.Cells.Plane
