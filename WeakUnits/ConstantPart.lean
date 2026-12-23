module
public import WeakUnits.PrincipalStage

@[expose] public section

/-! # Gluing the prescribed old labels to the common value at the principal globe -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

theorem factor {i : S.punctured.Obj} (f : C.hom x i.src) (g : C.hom x S.globe.src)
    (h : ¬ B.has (P.res f i.label)) (e : P.res g S.globe.label = P.res f i.label) :
    f = C.mul g (S.leg i) := by
  obtain ⟨rfl,w⟩ := S.atomic g (fun t => h ((congrArg B.has e).mp t))
  obtain rfl := eq_of_heq w
  exact (S.unique i f (e.symm.trans (P.ident _))).trans (C.left _).symm

theorem combine (a : (S.target d).obj n) (t : K.obj n) :
    ∃ q, Agrees B S.globe.label (d.base.val t trivial) (read a t (Arrow.ident _)) q :=
  Single.join (Atomic.single S.atomic) (fun f h => (read_old a t _ f h).symm)

noncomputable def lower (a : (S.target d).obj n) (t : K.obj n) : Label S.domain (T.level n) :=
  (combine a t).choose

theorem lower_old (a : (S.target d).obj n) (t : K.obj n) (s : P.obj x) (h : B.has s) :
    (lower a t).val s (S.old _ h) = (d.base.val t trivial).val s h :=
  Label.at_eq (combine a t).choose_spec.1 s h

theorem lower_base (a : (S.target d).obj n) (t : K.obj n) :
    (lower a t).val S.globe.label (occurs _ _) = read a t (Arrow.ident _) :=
  (combine a t).choose_spec.2

theorem lower_nat (a : (S.target d).obj n) (t : K.obj n) (u : Arrow m n) :
    lower ((S.target d).act u a) (K.act u t) = (lower a t).post (T.operator u) := by
  apply join_ext
  · exact (combine _ _).choose_spec.1.trans ((d.base.natural u t trivial).trans
      (congrArg (fun q => Label.post q (T.operator u)) (combine a t).choose_spec.1.symm))
  exact (lower_base _ _).trans ((read_nat a t (Arrow.ident n) u).trans
    (congrArg ((T.obj _).act u) (lower_base a t).symm))

theorem lower_given (a : (S.target d).obj n) (t : K.obj n) (h : U.has t) :
    lower a t = (d.given.val t h).restr (top S.domain) :=
  join_ext ((combine a t).choose_spec.1.trans (Pasting.val_eq d.agree t h).symm)
    ((lower_base a t).trans (read_given a t _ h))

theorem lower_strict (a : d.solutions.obj n) (t : K.obj n) :
    lower (S := S) ((d.localize S.globe.label).app a) t =
      (a.val.app (t,Arrow.ident _)).restr (top S.domain) :=
  join_ext ((combine _ _).choose_spec.1.trans (a.property t (Arrow.ident _)).2.symm)
    (lower_base _ _)

end Stage

end WeakUnits.Theta.Attachment
