module
public import WeakUnits.IntermediateEvaluation

@[expose] public section

/-! # Assembly of a coherent family to an intermediate extension -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}

noncomputable def assemble (S : Stage B) (d : Problem B T U) :
    Map (times (S.family d).limit K) ((S.intermediate).maps T) where
  app a :=
    { val := fun _ =>
        { app := fun s => interpret ((S.family d).limit.act s.2 a.1) (K.act s.2 a.2) s.1
          natural := fun u s =>
            (congr (congrArg (fun a t => interpret a t (RelativeEntry.change u s.1))
              ((S.family d).limit.comp u s.2 a.1).symm) (K.comp u s.2 a.2).symm).trans
                (vertical ((S.family d).limit.act s.2 a.1) (K.act s.2 a.2) s.1 u) }
      natural := fun f s => horizontal _ _ f s.1 }
  natural u a := Transform.ext fun _ _ s => by
    have e := congr (congrArg (fun a t => interpret a t s.1)
      ((S.family d).limit.comp s.2 u a.1)) (K.comp s.2 u a.2)
    exact e

theorem assemble_base (a : (S.family d).limit.obj n) (t : K.obj n) :
    (restrict S T).app ((assemble S d).app (a,t)) = d.base.val t trivial := by
  apply Label.ext
  intro x s h
  let q := (S.inclusion.val x).app (m := n) ⟨s,h⟩
  exact (congr (congrArg (fun a t => interpret a t q) ((S.family d).limit.ident a)) (K.ident t)).trans
    (on_domain a t q h)

theorem assemble_given (a : (S.family d).limit.obj n) (t : K.obj n) (h : U.has t) :
    (assemble S d).app (a,t) = (start S T).app (d.given.val t h) :=
  Transform.ext fun _ _ s => (on_given ((S.family d).limit.act s.2 a) _ (U.stable s.2 h) s.1).trans
    (Label.at_eq (d.given.natural s.2 t h) _ trivial)

end Stage.Intermediate

end WeakUnits.Theta.Attachment
