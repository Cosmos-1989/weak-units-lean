module
public import WeakUnits.IntermediateFillers

@[expose] public section

/-! # Evaluating an unbased cone on the new labels of the intermediate presheaf -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}

def atString (a : (S.family d).limit.obj n) (t : K.obj n) (p : Bar.String S.punctured n) :=
  read (a.val p (Arrow.ident _)) t (Arrow.ident _)

theorem atString_nat (a : (S.family d).limit.obj n) (t : K.obj n)
    (p : Bar.String S.punctured n) (u : Arrow m n) :
    (T.act (p.front u).val).app
      (atString ((S.family d).limit.act u a) (K.act u t) (p.res u)) =
        (T.obj p.first.src).act u (atString a t p) := by
  exact (congrArg (fun r : (d.atSection p.first.label).obj m =>
    read r (K.act u t) (Arrow.ident _)) (a.natural u p (Arrow.ident n)).symm).trans
      (read_nat _ t (Arrow.ident n) u)

def fresh (a : (S.family d).limit.obj n) (t : K.obj n) (s : RelativeEntry B S.domain x n)
    (h : ¬ B.has s.label) : (T.obj x).obj n :=
  (T.act (s.trace h).first.2.val).app (atString a t
    ((s.trace h).post (presentations S.domain s.label).forget))

theorem fresh_nat (a : (S.family d).limit.obj n) (t : K.obj n) (s : RelativeEntry B S.domain x n)
    (h : ¬ B.has s.label) (u : Arrow m n) :
    fresh ((S.family d).limit.act u a) (K.act u t) (RelativeEntry.change u s) h =
      (T.obj x).act u (fresh a t s h) := by
  let p := s.trace h
  let q := p.post (presentations S.domain s.label).forget
  let f := p.first.2.val
  have e : C.mul f (q.front u).val = (p.res u).first.2.val :=
    congrArg Subtype.val (p.front u).property
  exact (congrArg (fun g => (T.act g).app
    (atString ((S.family d).limit.act u a) (K.act u t) (q.res u))) e.symm).trans
    ((T.comp _ _ _).symm.trans
      ((congrArg (T.act f).app (atString_nat a t q u)).trans ((T.act f).natural u _)))

end Stage.Intermediate

end WeakUnits.Theta.Attachment
