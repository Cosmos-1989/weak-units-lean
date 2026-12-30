module
public import WeakUnits.IntermediateValues

@[expose] public section

/-! # Restriction laws for the intermediate evaluation with fixed old labels -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}

noncomputable def interpret (a : (S.family d).limit.obj n) (t : K.obj n)
    (s : RelativeEntry B S.domain x n) : (T.obj x).obj n := by
  classical
  exact if h : B.has s.label then (d.base.val t trivial).val s.label h else fresh a t s h

theorem on_domain (a : (S.family d).limit.obj n) (t : K.obj n) (s : RelativeEntry B S.domain x n)
    (h : B.has s.label) :
    interpret a t s = (d.base.val t trivial).val s.label h := by
  unfold interpret
  exact dite_eq_left h

theorem outside (a : (S.family d).limit.obj n) (t : K.obj n) (s : RelativeEntry B S.domain x n)
    (h : ¬ B.has s.label) : interpret a t s = fresh a t s h := by
  unfold interpret
  exact dite_eq_right h

theorem vertical (a : (S.family d).limit.obj n) (t : K.obj n) (s : RelativeEntry B S.domain x n)
    (u : Arrow m n) :
    interpret ((S.family d).limit.act u a) (K.act u t) (RelativeEntry.change u s) =
      (T.obj x).act u (interpret a t s) := by
  by_cases h : B.has s.label
  · exact (on_domain ((S.family d).limit.act u a) (K.act u t) (RelativeEntry.change u s) h).trans ((Label.at_eq (d.base.natural u t trivial) s.label h).trans
      (congrArg ((T.obj x).act u) (on_domain a t s h).symm))
  exact (outside ((S.family d).limit.act u a) (K.act u t) (RelativeEntry.change u s) h).trans ((fresh_nat a t s h u).trans
    (congrArg ((T.obj x).act u) (outside a t s h).symm))

theorem horizontal (a : (S.family d).limit.obj n) (t : K.obj n) (f : C.hom x y)
    (s : RelativeEntry B S.domain y n) :
    interpret a t (RelativeEntry.pull f s) = (T.act f).app (interpret a t s) := by
  by_cases h : B.has s.label
  · exact (on_domain _ _ _ (B.stable f h)).trans
      (((d.base.val t trivial).natural f s.label h).trans (congrArg (T.act f).app
        (on_domain a t s h).symm))
  rw [outside a t s h]
  let p := s.trace h
  let q := p.post (presentations S.domain s.label).forget
  let g := p.first.2.val
  refine Eq.trans ?_ (T.comp f g (atString a t q)).symm
  by_cases l : B.has (P.res f s.label)
  · have e : P.res (C.mul f g) q.first.label = P.res f s.label :=
      (P.comp _ _ _).symm.trans (congrArg (P.res f) p.first.2.property)
    have r := (congrArg B.has e).mpr l
    exact (on_domain _ _ _ l).trans (((d.base.val t trivial).congr l r e.symm).trans
      (read_old (a.val q (Arrow.ident _)) t (Arrow.ident _) (C.mul f g) r).symm)
  exact outside _ _ _ l

theorem on_given (a : (S.family d).limit.obj n) (t : K.obj n) (h : U.has t)
    (s : RelativeEntry B S.domain x n) :
    interpret a t s = (d.given.val t h).val s.label trivial := by
  by_cases v : B.has s.label
  · exact (on_domain _ _ _ v).trans ((d.fixed t h _ v).symm)
  let p := s.trace v
  let q := p.post (presentations S.domain s.label).forget
  exact (outside _ _ _ v).trans ((congrArg (T.act p.first.2.val).app
    (read_given (a.val q (Arrow.ident _)) t (Arrow.ident _) h)).trans
      (((d.given.val t h).natural p.first.2.val _ trivial).symm.trans
        ((d.given.val t h).congr _ _ p.first.2.property)))

end Stage.Intermediate

end WeakUnits.Theta.Attachment
