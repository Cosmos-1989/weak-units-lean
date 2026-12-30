module
public import WeakUnits.IntermediateConeIsomorphism
public import WeakUnits.StageObstruction

@[expose] public section

/-! # Restriction to the globe in every presentation, including on its boundary -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}

def chart (S : Stage B) (f : C.hom x S.globe.src) (p : Bar.String S.punctured n) :=
  (S.upper.val x).app (((BoundaryTensor.variablePart S.sphere
    (nerve S.punctured)).val x).app (m := n) (f,p))

theorem restriction (f : C.hom x S.globe.src) (p : Bar.String S.punctured n) :
    chart S f p = (RelativeEntry.display B p).pull (C.mul f (S.leg p.first)) := by
  refine RelativeEntry.ext ((congrArg (P.res f) (S.value p.first)).symm.trans
    (P.comp _ _ _)) (fun _ _ => rfl) ?_
  intro h i
  apply heq_of_eq
  exact (S.first_around f p).trans ((C.right _).symm.trans
    (congrArg (C.mul (C.mul f (S.leg p.first)))
      (RelativeEntry.first_display B p (fun e => p.first.out (S.old _ e))).symm))

abbrev familyMap (S : Stage B) (d : Problem B T U) :=
  (unpack S d).thenMap (S.based d).projMap.onLimit

theorem evaluation (a : (choices S d).obj n) (p : Bar.String S.punctured m)
    (v : Arrow m n) (f : C.hom x S.globe.src) (t : K.obj m) :
    valueAt a t v (chart S f p) =
      (T.act f).app (read (((familyMap S d).app a).val p v) t (Arrow.ident _)) := by
  rw [restriction]
  exact (value_pull a t v (RelativeEntry.display B p) _).trans (T.comp _ _ _).symm

theorem at_boundary (a : (choices S d).obj n) (p : Bar.String S.punctured m)
    (v : Arrow m n) (f : C.hom x S.globe.src) (h : S.sphere.has f) (t : K.obj m) :
    valueAt a t v (chart S f p) =
      (d.base.val t trivial).val (P.res f S.globe.label) h :=
  value_old a t v (chart S f p) h

end Stage.Intermediate

end WeakUnits.Theta.Attachment
