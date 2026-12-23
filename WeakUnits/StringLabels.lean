module
public import WeakUnits.ConstantPart

@[expose] public section

/-! # Reading a coherent cone on a string of labelled factorizations -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

abbrev Coherent (S : Stage B) (d : Problem B T U) := (S.based d).limit.space

def atString (a : (S.Coherent d).obj n) (t : K.obj n) (p : Bar.String S.punctured n) :=
  read (a.cone.val p (Arrow.ident _)) t (Arrow.ident _)

theorem atString_nat (a : (S.Coherent d).obj n) (t : K.obj n)
    (p : Bar.String S.punctured n) (u : Arrow m n) :
    (T.act (p.front u).val).app
      (atString ((S.Coherent d).act u a) (K.act u t) (p.res u)) =
        (T.obj p.first.src).act u (atString a t p) := by
  exact (congrArg (fun r : (d.atSection p.first.label).obj m =>
    read r (K.act u t) (Arrow.ident _)) (a.cone.natural u p (Arrow.ident n)).symm).trans
      (read_nat _ t (Arrow.ident n) u)

theorem atString_globe (a : (S.Coherent d).obj n) (t : K.obj n)
    (p : Bar.String S.punctured n) :
    (T.act (S.leg p.first)).app (atString a t p) = read a.value t (Arrow.ident _) :=
  congrArg (fun r => read (d := d) (s := S.globe.label) r t (Arrow.ident n))
    ((a.constant p (Arrow.ident n)).trans ((S.target d).ident _))

theorem atString_lower (a : (S.Coherent d).obj n) (t : K.obj n)
    (p : Bar.String S.punctured n) (f : C.hom x p.first.src)
    (h : S.domain.has (P.res f p.first.label)) :
    (T.act f).app (atString a t p) = (lower a.value t).val _ h := by
  by_cases old : B.has (P.res f p.first.label)
  · exact (read_old _ _ _ _ old).trans (lower_old _ _ _ old).symm
  obtain ⟨g,e⟩ := h.resolve_left old
  have w := factor (S := S) (i := p.first) f g old e
  refine Eq.trans (congrArg (fun i => (T.act i).app (atString a t p)) w) ?_
  exact (T.comp _ _ _).symm.trans ((congrArg (T.act g).app
    ((atString_globe a t p).trans (lower_base a.value t).symm)).trans
    (((lower a.value t).natural g _ (occurs _ _)).symm.trans
      ((lower a.value t).congr _ h e)))

def fresh (a : (S.Coherent d).obj n) (t : K.obj n) (s : Entry S.domain x n)
    (h : ¬ S.domain.has s.label) : (T.obj x).obj n :=
  (T.act (s.trace h).first.2.val).app (atString a t
    ((s.trace h).post (presentations S.domain s.label).forget))

theorem fresh_nat (a : (S.Coherent d).obj n) (t : K.obj n) (s : Entry S.domain x n)
    (h : ¬ S.domain.has s.label) (u : Arrow m n) :
    fresh ((S.Coherent d).act u a) (K.act u t) (Entry.change u s) h =
      (T.obj x).act u (fresh a t s h) := by
  let p := s.trace h
  let q := p.post (presentations S.domain s.label).forget
  let f := p.first.2.val
  have e : C.mul f (q.front u).val = (p.res u).first.2.val :=
    congrArg Subtype.val (p.front u).property
  exact (congrArg (fun g => (T.act g).app
    (atString ((S.Coherent d).act u a) (K.act u t) (q.res u))) e.symm).trans
    ((T.comp _ _ _).symm.trans
      ((congrArg (T.act f).app (atString_nat a t q u)).trans ((T.act f).natural u _)))

end Stage

end WeakUnits.Theta.Attachment
