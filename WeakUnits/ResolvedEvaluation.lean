module
public import WeakUnits.StringLabels

@[expose] public section

/-! # Assembling a strict simplicial label on the relative replacement -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

noncomputable def interpret (a : (S.Coherent d).obj n) (t : K.obj n)
    (s : Entry S.domain x n) : (T.obj x).obj n := by
  classical
  exact if h : S.domain.has s.label then (lower a.value t).val s.label h else fresh a t s h

theorem on_domain (a : (S.Coherent d).obj n) (t : K.obj n) (s : Entry S.domain x n)
    (h : S.domain.has s.label) :
    interpret a t s = (lower a.value t).val s.label h := by
  unfold interpret
  exact dite_eq_left h

theorem outside (a : (S.Coherent d).obj n) (t : K.obj n) (s : Entry S.domain x n)
    (h : ¬ S.domain.has s.label) : interpret a t s = fresh a t s h := by
  unfold interpret
  exact dite_eq_right h

theorem vertical (a : (S.Coherent d).obj n) (t : K.obj n) (s : Entry S.domain x n)
    (u : Arrow m n) :
    interpret ((S.Coherent d).act u a) (K.act u t) (Entry.change u s) =
      (T.obj x).act u (interpret a t s) := by
  by_cases h : S.domain.has s.label
  · exact (on_domain ((S.Coherent d).act u a) (K.act u t) (Entry.change u s) h).trans ((Label.at_eq (lower_nat a.value t u) s.label h).trans
      (congrArg ((T.obj x).act u) (on_domain a t s h).symm))
  exact (outside ((S.Coherent d).act u a) (K.act u t) (Entry.change u s) h).trans ((fresh_nat a t s h u).trans
    (congrArg ((T.obj x).act u) (outside a t s h).symm))

theorem horizontal (a : (S.Coherent d).obj n) (t : K.obj n) (f : C.hom x y)
    (s : Entry S.domain y n) :
    interpret a t (Entry.pull f s) = (T.act f).app (interpret a t s) := by
  by_cases h : S.domain.has s.label
  · exact (on_domain _ _ _ (S.domain.stable f h)).trans
      (((lower a.value t).natural f s.label h).trans (congrArg (T.act f).app
        (on_domain a t s h).symm))
  rw [outside a t s h]
  let p := s.trace h
  let q := p.post (presentations S.domain s.label).forget
  let g := p.first.2.val
  refine Eq.trans ?_ (T.comp f g (atString a t q)).symm
  by_cases l : S.domain.has (P.res f s.label)
  · have e : P.res (C.mul f g) q.first.label = P.res f s.label :=
      (P.comp _ _ _).symm.trans (congrArg (P.res f) p.first.2.property)
    have r := (congrArg S.domain.has e).mpr l
    exact (on_domain _ _ _ l).trans (((lower a.value t).congr l r e.symm).trans
      (atString_lower a t q (C.mul f g) r).symm)
  exact outside _ _ _ l

theorem on_given (a : (S.Coherent d).obj n) (t : K.obj n) (h : U.has t)
    (s : Entry S.domain x n) :
    interpret a t s = (d.given.val t h).val s.label trivial := by
  by_cases v : S.domain.has s.label
  · exact (on_domain _ _ _ v).trans (Label.at_eq (lower_given a.value t h) _ v)
  let p := s.trace v
  let q := p.post (presentations S.domain s.label).forget
  exact (outside _ _ _ v).trans ((congrArg (T.act p.first.2.val).app
    (read_given (a.cone.val q (Arrow.ident _)) t (Arrow.ident _) h)).trans
      (((d.given.val t h).natural p.first.2.val _ trivial).symm.trans
        ((d.given.val t h).congr _ _ p.first.2.property)))

end Stage

end WeakUnits.Theta.Attachment
