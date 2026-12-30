module
public import WeakUnits.RelativeAssembly
public import WeakUnits.ConnectedConstants

@[expose] public section

/-! # An unbased homotopy limit for all new sections at once -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}
namespace Problem
open Pasting.Fillers (Acyclic)
variable {d : Problem B T U}

abbrev sections (d : Problem B T U) := (d.diagram B).limit

def cone (d : Problem B T U) : Map d.solutions (d.diagram B).limit where
  app t :=
    { val := fun p u => (d.localize p.first.label).app (d.solutions.act u t)
      natural := fun v p u => (d.localize_natural (p.front v).val (p.front v).property
        (d.solutions.act (v.comp u) t)).symm }
  natural _ _ := rfl

def atString (a : (d.sections).obj n) (t : K.obj n) (p : Bar.String (index B) n) :=
  read (a.val p (Arrow.ident _)) t (Arrow.ident _)

theorem atString_nat (a : (d.sections).obj n) (t : K.obj n)
    (p : Bar.String (index B) n) (u : Arrow m n) :
    (T.act (p.front u).val).app
      (atString ((d.sections).act u a) (K.act u t) (p.res u)) =
        (T.obj p.first.src).act u (atString a t p) := by
  exact (congrArg (fun r : (d.atSection p.first.label).obj m =>
    read r (K.act u t) (Arrow.ident _)) (a.natural u p (Arrow.ident n)).symm).trans
      (read_nat _ t (Arrow.ident n) u)

def fresh (a : (d.sections).obj n) (t : K.obj n) (s : Entry B x n)
    (h : ¬ B.has s.label) : (T.obj x).obj n :=
  (T.act (s.trace h).first.2.val).app (atString a t
    ((s.trace h).post (presentations B s.label).forget))

theorem fresh_nat (a : (d.sections).obj n) (t : K.obj n) (s : Entry B x n)
    (h : ¬ B.has s.label) (u : Arrow m n) :
    fresh ((d.sections).act u a) (K.act u t) (Entry.change u s) h =
      (T.obj x).act u (fresh a t s h) := by
  let p := s.trace h
  let q := p.post (presentations B s.label).forget
  let f := p.first.2.val
  have e : C.mul f (q.front u).val = (p.res u).first.2.val :=
    congrArg Subtype.val (p.front u).property
  exact (congrArg (fun g => (T.act g).app
    (atString ((d.sections).act u a) (K.act u t) (q.res u))) e.symm).trans
    ((T.comp _ _ _).symm.trans
      ((congrArg (T.act f).app (atString_nat a t q u)).trans ((T.act f).natural u _)))

end Problem
end WeakUnits.Theta.Attachment
