module
public import WeakUnits.CellTranslations
public import WeakUnits.TowerVertices
public import WeakUnits.BinaryLayers
public import WeakUnits.BinarySets

@[expose] public section

variable {width : Nat}

/-! # Equivalence of the strict operations via the two recursive cell tests -/

namespace WeakUnits.Cells.Native.Tower.Coord
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf ClassOf Related atoms down)
noncomputable section
variable {B C : Type} {d n : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B}

open Labels.Binary
variable {V : Tower width T n} {U : Tower width S n} {f : FaceMap T S} {i : Fin width} {b : C} {z : B}

theorem left_iff (r : U.Recursive) (s : V.Recursive) (u : Strict f V U)
    (j : S.P i (f.map b) a z)
    (e : Realizable V.marks U.marks U.marks (left j u.onNerve)) :
    Effective V.marks U.marks U.marks (left j u.onNerve) ↔ leftDK u j := by
  induction u with
  | last p => exact ground _ _ _ _
  | @step C B d n T S f h A' A V U p q ih =>
    let k := leftRules (n := n) h j q.onNerve
    have δ := J.boundary (U := U) h
    have g := outerLeft r.test s.test (by omega) (J.ready r.tail) (J.ready s.tail) a b
    refine (k.step g e).trans ?_
    rw [related r,leftDK]
    refine and_congr Iff.rfl (forall_congr' fun y => forall_congr' fun y' =>
      forall_congr' fun x => forall_congr' fun x' => ?_)
    exact ih (b := bd y y') r.tail s.tail (low j (p.val b y) (p.val b y') x x')
      (k.descend y y' x x' e)


theorem right_iff (r : U.Recursive) (s : V.Recursive) (u : Strict f V U)
    (j : S.P i a (f.map b) z)
    (e : Realizable U.marks V.marks U.marks (right j u.onNerve)) :
    Effective U.marks V.marks U.marks (right j u.onNerve) ↔ rightDK u j := by
  induction u with
  | last p => exact ground _ _ _ _
  | @step C B d n T S f h A' A V U p q ih =>
    let k := rightRules (n := n) h j q.onNerve
    have δ := J.boundary (U := U) h
    have g := outerRight r.test s.test (by omega) (J.ready r.tail) (J.ready s.tail) a b
    refine (k.step g e).trans ?_
    rw [related r,rightDK]
    refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun x' =>
      forall_congr' fun y => forall_congr' fun y' => ?_)
    exact ih (b := bd y y') r.tail s.tail (low j x x' (p.val b y) (p.val b y'))
      (k.descend x x' y y' e)

end
end WeakUnits.Cells.Native.Tower.Coord
