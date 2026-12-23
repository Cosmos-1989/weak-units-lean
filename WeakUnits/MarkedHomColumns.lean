module
public import WeakUnits.LocalDK
public import WeakUnits.SelectorProduct

@[expose] public section

/-! # Marked hom diagrams at two named vertices -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Disks (globes)
open Realization (realize insert send Pointwise)
open Outer (CompleteSegal ob)
open Outer.Action (atPair hom)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)
open Assembly (pairMarks)
noncomputable section
namespace NamedColumn
variable {n : Nat} {P Q R : Space (site (n+1))} {X Y Z : Space (site n)}
  {M : Marking (globes (n+1)) P} {N : Marking (globes (n+1)) Q} {H : Marking (globes (n+1)) R}
  {A : Marking (globes n) X} {B : Marking (globes n) Y} {D : Marking (globes n) Z}
  {a b : (P.obj (theta (n+1)).pt).obj 0} {c d : (Q.obj (theta (n+1)).pt).obj 0}


abbrev V (P : Space (site (n+1))) := (P.obj (theta (n+1)).pt).obj 0

def vertex (M : Marking (globes (n+1)) P) (a : V P) :
    (ob (C := theta n) (realize M)).obj 0 := ((insert M).val _).app a

abbrev room (M : Marking (globes (n+1)) P) (a b : V P) :=
  hom (C := theta n) (realize M) (vertex M a) (vertex M b)

theorem complete (M : Marking (globes (n+1)) P) (a b : V P) : CompleteSegal (room M a b) :=
  (Realization.complete M).family.hom rfl

structure Column (M : Marking (globes (n+1)) P) (a b : V P) (A : Marking (globes n) X) where
  edge : ∀ t, Pasting.Map (X.obj t) (P.obj (susp t))
  src : ∀ t {k} (v : (X.obj t).obj k),
    (P.act (source t) (vertex_mem (site n) _ _)).app ((edge t).app v) =
      (P.obj (theta (n+1)).pt).constant a k
  tgt : ∀ t {k} (v : (X.obj t).obj k),
    (P.act (target t) (vertex_mem (site n) _ _)).app ((edge t).app v) =
      (P.obj (theta (n+1)).pt).constant b k
  natural : ∀ {s t} (g : (theta n).hom s t) (p : (site n).has g) {k} (v : (X.obj t).obj k),
    (edge s).app ((X.act g p).app v) = (P.act (up g) (up_mem p)).app ((edge t).app v)
  marks : ∀ i v, A.has i v → M.has i.succ ((edge _).app v)

variable (U : Column M a b A)

def Column.inner : Mor X (restrict (site n) (room M a b)) where
  val t :=
    { app v := ⟨((insert M).val (susp t)).app ((U.edge t).app v),
        ((insert M).natural (source t) (vertex_mem (site n) _ _) _).symm.trans
          ((congrArg ((insert M).val _).app (U.src t v)).trans
            (((insert M).val _).natural (Pasting.Arrow.drop _) a)),
        ((insert M).natural (target t) (vertex_mem (site n) _ _) _).symm.trans
          ((congrArg ((insert M).val _).app (U.tgt t v)).trans
            (((insert M).val _).natural (Pasting.Arrow.drop _) b))⟩
      natural u v := Subtype.ext (congrArg ((insert M).val _).app ((U.edge t).natural u v) |>.trans
        (((insert M).val _).natural u _)) }
  natural g p v := Subtype.ext ((congrArg ((insert M).val _).app (U.natural g p v)).trans
    ((insert M).natural (up g) (up_mem p) _))

theorem Column.valid : (A.valid (room M a b)).has U.inner.plain := by
  intro i v t
  have z := Outer.Transport.reflect (m := 0)
    (Outer.Action.forget (C := theta n) (X := realize M) (vertex M a) (vertex M b))
    (Realization.complete M).family.next (Outer.Transport.full_pair _ _) i
  apply z
  have e := (U.edge ((globes n).upper i)).natural (Pasting.Arrow.drop 0) v
  exact (congrArg ((realize M).act ((globes (n+1)).arrow i.succ)).saturation.has
    (congrArg (((insert M).val (susp ((globes n).upper i))).app (m := 0)) e)).mpr
      (Realization.marked M _ _ (U.marks i v t))

def Column.lift : Transform (realize A) (room M a b) :=
  ((Realization.adjoints A (complete M a b) _).mpr U.valid).choose

theorem Column.square : (insert A).seq (arrow (site n) U.lift) = U.inner :=
  ((Realization.adjoints A (complete M a b) _).mpr U.valid).choose_spec

def Column.Good := Pointwise U.lift

end NamedColumn
end
end WeakUnits.Theta.Positive
