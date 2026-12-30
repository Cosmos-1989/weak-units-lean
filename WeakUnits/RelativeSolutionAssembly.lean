module
public import WeakUnits.RelativeSolutionEvaluation

@[expose] public section

/-! # Assembling the cone into the relative simplicial replacement -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}
namespace Problem
open Pasting.Fillers (Acyclic)
variable {d : Problem B T U}

theorem unchanged (B : Part P) : Below B B := fun _ h => h

theorem on_solution (a : d.solutions.obj n) (t : K.obj n) (s : Entry B x n) :
    interpret ((d.cone).app a) t s = (a.val.app (t,Arrow.ident _)).val s.label trivial := by
  by_cases h : B.has s.label
  · exact (on_domain _ _ _ h).trans (Label.at_eq (a.property t (Arrow.ident _)).2 s.label h |>.symm)
  let p := s.trace h
  let b := a.val.app (t,Arrow.ident n)
  exact (outside _ _ _ h).trans (((b.natural p.first.2.val p.first.1.label trivial).symm).trans
    (b.congr _ _ p.first.2.property))

noncomputable def assemble (d : Problem B T U) :
    Map (times (d.sections) K) ((resolution B).maps T) where
  app a :=
    { val := fun _ =>
        { app := fun s => interpret ((d.sections).act s.2 a.1) (K.act s.2 a.2) s.1
          natural := fun u s =>
            (congr (congrArg (fun a t => interpret a t (Entry.change u s.1))
              ((d.sections).comp u s.2 a.1).symm) (K.comp u s.2 a.2).symm).trans
                (vertical ((d.sections).act s.2 a.1) (K.act s.2 a.2) s.1 u) }
      natural := fun f s => horizontal _ _ f s.1 }
  natural u a := Transform.ext fun _ _ s => by
    have e := congr (congrArg (fun a t => interpret a t s.1)
      ((d.sections).comp s.2 u a.1)) (K.comp s.2 u a.2)
    exact e

theorem assemble_base (a : (d.sections).obj n) (t : K.obj n) :
    (previousMap (unchanged B) T).app ((d.assemble).app (a,t)) = d.base.val t trivial := by
  apply Label.ext
  intro x s h
  let q := ((previous (unchanged B)).val x).app (m := n) ⟨s,h⟩
  exact (congr (congrArg (fun a t => interpret a t q) ((d.sections).ident a)) (K.ident t)).trans
    (on_domain a t q h)

theorem assemble_given (a : (d.sections).obj n) (t : K.obj n) (h : U.has t) :
    (d.assemble).app (a,t) = (resolve B T).app (d.given.val t h) :=
  Transform.ext fun _ _ s => (on_given ((d.sections).act s.2 a) _ (U.stable s.2 h) s.1).trans
    (Label.at_eq (d.given.natural s.2 t h) _ trivial)

theorem assemble_solution (a : d.solutions.obj n) (t : K.obj n) :
    (d.assemble).app ((d.cone).app a,t) =
      (resolve B T).app (Pasting.Fillers.evaluate a t) :=
  Transform.ext fun _ _ s =>
    (on_solution (d.solutions.act s.2 a) (K.act s.2 t) s.1).trans
      (Label.at_eq (a.val.natural s.2 (t,Arrow.ident _)) s.1.label trivial)

end Problem
end WeakUnits.Theta.Attachment
