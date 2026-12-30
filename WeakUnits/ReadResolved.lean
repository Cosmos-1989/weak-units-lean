module
public import WeakUnits.PresentationEntry

@[expose] public section

/-! # Values of a resolved filler at arbitrary simplex parameters -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
variable {S : Stage B} {d : Problem B T U}
variable (a : (S.resolved d).obj n)

def valueAt (t : K.obj m) (v : Arrow m n) (s : Entry S.domain x m) :=
  ((a.val.app (t,v)).val x).app (s,Arrow.ident _)

theorem value_natural (t : K.obj m) (v : Arrow m n) (s : Entry S.domain x m)
    (u : Arrow k m) :
    valueAt a (K.act u t) (u.comp v) (s.change u) = (T.obj x).act u (valueAt a t v s) :=
  (congrArg (fun q : ((resolution S.domain).maps T).obj k =>
    (q.val x).app (m := k) (s.change u,Arrow.ident k)) (a.val.natural u (t,v))).trans
      (((a.val.app (t,v)).val x).natural u (s,Arrow.ident m))

theorem value_pull (t : K.obj m) (v : Arrow m n) (s : Entry S.domain x m)
    (f : C.hom y x) :
    valueAt a t v (s.pull f) = (T.act f).app (valueAt a t v s) :=
  (a.val.app (t,v)).natural f (s,Arrow.ident _)

theorem value_old (t : K.obj m) (v : Arrow m n) (s : Entry S.domain x m) (h : B.has s.label) :
    valueAt a t v s = (d.base.val t trivial).val s.label h := by
  let q := ((previous S.old).val x).app (m := m) ⟨s.label,h⟩
  exact (congrArg (valueAt a t v) (show s = q from Entry.old_ext rfl (S.old _ h))).trans
    (Label.at_eq (a.property t v).2 _ h)

theorem value_given (t : K.obj m) (v : Arrow m n) (s : Entry S.domain x m) (h : U.has t) :
    valueAt a t v s = (d.given.val t h).val s.label trivial :=
  (congrArg (fun q : ((resolution S.domain).maps T).obj m =>
    (q.val x).app (m := m) (s,Arrow.ident m)) ((a.property t v).1 h)).trans
      ((T.obj x).ident _)

end Stage
end WeakUnits.Theta.Attachment
