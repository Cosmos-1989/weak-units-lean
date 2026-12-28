module
public import WeakUnits.TowerProduct

@[expose] public section

/-! # The positive nerve of a tower product in every shape -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable (f : FaceMap R S) (g : FaceMap R T)

def project (U : Tower w S n) (V : Tower w T n) (t : (theta n).Obj) (a : D)
    (x : ((product f g U V).obj.system.atShape t).X a) :
    (U.system.atShape t).X (f.map a) × (V.system.atShape t).X (g.map a) :=
  (((product f g U V).fst.onNerve.atShape t).val a x,
   ((product f g U V).snd.onNerve.atShape t).val a x)

def merge (U : Tower w S n) (V : Tower w T n) (t : (theta n).Obj) (a : D)
    (x : (U.system.atShape t).X (f.map a)) (y : (V.system.atShape t).X (g.map a)) :
    ((product f g U V).obj.system.atShape t).X a := by
  induction U generalizing C D with
  | last A => cases V with | last L => exact (x,y)
  | step h A U ih =>
    cases V with
    | step _ L V =>
      exact ⟨fun j p => (x.node j p,y.node j p),
        fun j => ih (first f g A L).next (second f g A L).next V _ _ (x.cell j) (y.cell j)⟩

theorem project_merge (U : Tower w S n) (V : Tower w T n) (t : (theta n).Obj) (a : D)
    (x : (U.system.atShape t).X (f.map a)) (y : (V.system.atShape t).X (g.map a)) :
    project f g U V t a (merge f g U V t a x y) = (x,y) := by
  induction U generalizing C D with
  | last A => cases V with | last L => rfl
  | step h A U ih =>
    cases V with
    | step _ L V =>
      let z (j : Fin t.len) := ih (first f g A L).next (second f g A L).next V (t.slot j)
        (bd (A := pair f g A L) (a := a) (x.node j.val (Nat.le_of_lt j.isLt),y.node j.val (Nat.le_of_lt j.isLt))
          (x.node (j.val+1) j.isLt,y.node (j.val+1) j.isLt)) (x.cell j) (y.cell j)
      exact Prod.ext (String.ext (fun _ _ => rfl) fun j => heq_of_eq (congrArg Prod.fst (z j)))
        (String.ext (fun _ _ => rfl) fun j => heq_of_eq (congrArg Prod.snd (z j)))

theorem merge_project (U : Tower w S n) (V : Tower w T n) (t : (theta n).Obj) (a : D)
    (x : ((product f g U V).obj.system.atShape t).X a) :
    merge f g U V t a (project f g U V t a x).1 (project f g U V t a x).2 = x := by
  induction U generalizing C D with
  | last A => cases V with | last L => rfl
  | step h A U ih =>
    cases V with
    | step _ L V =>
      refine String.ext (fun _ _ => rfl) ?_
      intro j
      exact heq_of_eq (ih (first f g A L).next (second f g A L).next V _ _ (x.cell j))

end
end WeakUnits.Cells.Native.Tower.Tensor
