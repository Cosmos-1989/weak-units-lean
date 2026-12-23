module
public import WeakUnits.ResolvedEvaluation

@[expose] public section

/-! # A parameterized comparison on the replacement, relative to prescribed solutions -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

theorem on_solution (a : d.solutions.obj n) (t : K.obj n) (s : Entry S.domain x n) :
    interpret ((S.compare d).app a) t s = (a.val.app (t,Arrow.ident _)).val s.label trivial := by
  by_cases h : S.domain.has s.label
  · exact (on_domain _ _ _ h).trans (Label.at_eq (lower_strict (S := S) a t) s.label h)
  let p := s.trace h
  let b := a.val.app (t,Arrow.ident n)
  exact (outside _ _ _ h).trans (((b.natural p.first.2.val p.first.1.label trivial).symm).trans
    (b.congr _ _ p.first.2.property))

noncomputable def assemble (S : Stage B) (d : Problem B T U) :
    Map (times (S.Coherent d) K) ((resolution S.domain).maps T) where
  app a :=
    { val := fun _ =>
        { app := fun s => interpret ((S.Coherent d).act s.2 a.1) (K.act s.2 a.2) s.1
          natural := fun u s =>
            (congr (congrArg (fun a t => interpret a t (Entry.change u s.1))
              ((S.Coherent d).comp u s.2 a.1).symm) (K.comp u s.2 a.2).symm).trans
                (vertical ((S.Coherent d).act s.2 a.1) (K.act s.2 a.2) s.1 u) }
      natural := fun f s => horizontal _ _ f s.1 }
  natural u a := Transform.ext fun _ _ s => by
    have e := congr (congrArg (fun a t => interpret a t s.1)
      ((S.Coherent d).comp s.2 u a.1)) (K.comp s.2 u a.2)
    exact e

theorem assemble_base (a : (S.Coherent d).obj n) (t : K.obj n) :
    (previousMap S.old T).app ((S.assemble d).app (a,t)) = d.base.val t trivial := by
  apply Label.ext
  intro x s h
  let q := ((previous S.old).val x).app (m := n) ⟨s,h⟩
  exact (congr (congrArg (fun a t => interpret a t q) ((S.Coherent d).ident a)) (K.ident t)).trans
    ((on_domain a t q (S.old s h)).trans (lower_old _ _ _ h))

theorem assemble_given (a : (S.Coherent d).obj n) (t : K.obj n) (h : U.has t) :
    (S.assemble d).app (a,t) = (resolve S.domain T).app (d.given.val t h) :=
  Transform.ext fun _ _ s => (on_given ((S.Coherent d).act s.2 a) _ (U.stable s.2 h) s.1).trans
    (Label.at_eq (d.given.natural s.2 t h) _ trivial)

theorem assemble_solution (a : d.solutions.obj n) (t : K.obj n) :
    (S.assemble d).app ((S.compare d).app a,t) =
      (resolve S.domain T).app (Pasting.Fillers.evaluate a t) :=
  Transform.ext fun _ _ s =>
    (on_solution (d.solutions.act s.2 a) (K.act s.2 t) s.1).trans
      (Label.at_eq (a.val.natural s.2 (t,Arrow.ident _)) s.1.label trivial)

end Stage

end WeakUnits.Theta.Attachment
