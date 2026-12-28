module
public import WeakUnits.StrictNerve

@[expose] public section

/-! # Reading the outer ordinal map of a restricted representable from a core chart -/

namespace WeakUnits.Theta.Strings.Representable
open Site Collapse.Wreath
open Pasting (Arrow)
noncomputable section
variable {C D : Cat} {S : Support C} {F : Fun C D} {X : Shape C} {Y : Shape D}
  {x y : C.Obj}

abbrev model (F : Fun C D) (Y : Shape D) := (yo (C := wreath D) Y).pull F.slots
abbrev Data (S : Support C) (F : Fun C D) (X : Shape C) (Y : Shape D) :=
  Chart (model F Y) (coreColumns S X)

variable (p : Data S F X Y) (c : ConstantOn S)

def node (i : Nat) (hi : i ≤ X.len) : Nat :=
  (show Hom (F.onShape (pt C)) Y from p.obj i hi).outer.first

def col (i : Fin X.len) (g : C.hom x (X.slot i)) (h : (S.core (X.slot i)).has g) :
    Hom (F.onShape (susp x)) Y := (p.col i).val g h

theorem start (i : Fin X.len) (g : C.hom x (X.slot i)) h :
    (col p i g h).outer.atV 0 (Nat.zero_le _) = node p i.val (Nat.le_of_lt i.isLt) :=
  congrArg (fun v : Hom (F.onShape (pt C)) Y => v.outer.first) (p.left i g h)

theorem finish (i : Fin X.len) (g : C.hom x (X.slot i)) h :
    (col p i g h).outer.atV 1 (Nat.le_refl _) = node p (i.val+1) i.isLt :=
  congrArg (fun v : Hom (F.onShape (pt C)) Y => v.outer.first) (p.right i g h)

include c in
theorem adjacent (i : Fin X.len) :
    node p i.val (Nat.le_of_lt i.isLt) ≤ node p (i.val+1) i.isLt := by
  obtain ⟨_,g,h⟩ := core_point c (X.slot i)
  rw [← start p i g h,← finish p i g h]
  exact (col p i g h).outer.mono _ _ _ _ (Nat.zero_le _)

def axis (p : Data S F X Y) (c : ConstantOn S) : Arrow X.len Y.len where
  atV := node p
  bound i hi := (show Hom (F.onShape (pt C)) Y from p.obj i hi).outer.bound _ _
  mono := by
    intro i j hi hj h
    induction h with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      exact Nat.le_trans (ih (Nat.le_of_lt hj)) (adjacent p c ⟨j,hj⟩)

theorem hits (i : Fin X.len) (j : Fin Y.len) (g : C.hom x (X.slot i)) h
    (w : Cross (axis p c) i j) : Cross (col p i g h).outer (0 : Fin 1) j :=
  ⟨Nat.le_trans (Nat.le_of_eq (start p i g h)) w.1,
    Nat.lt_of_lt_of_le w.2 (Nat.le_of_eq (finish p i g h).symm)⟩

end
end WeakUnits.Theta.Strings.Representable
