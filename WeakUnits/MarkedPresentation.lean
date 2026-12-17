module
public import WeakUnits.MarkedNaturality

@[expose] public section

/-! # Existence of the parametric presentation by simultaneous paths to degeneracies -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
variable {W : Wide C} {P Q R : Space W} {B : Collapses C}

namespace Marking

theorem presentation (H : Forms W) (A : Marking B P) :
    ∃ (L : Pre C) (η : Mor P (restrict W L)), ∀ (K : Simp) (T : Pre C)
      (p : Mor (P.tensor K) (restrict W T)),
      (∃ q : Transform (L.tensor K) T, ∀ x n (u : (P.obj x).obj n) (s : K.obj n),
        (q.val x).app (m := n) ((η.val x).app u,s) = (p.val x).app (m := n) (u,s)) ↔
      ∀ i v, A.has i v → ∃ (b : Map K (T.obj (B.lower i)))
        (a : Map (times K (Pasting.simplex 1)) (T.obj (B.upper i))), ∀ n (s : K.obj n),
          (a.app (m := n) (s,Pasting.Cylinder.const 0 n) =
            (p.val (B.upper i)).app (m := n) ((P.obj _).constant v n,s)) ∧
          a.app (m := n) (s,Pasting.Cylinder.const 1 n) = (T.act (B.arrow i)).app (b.app s) := by
  refine ⟨A.realization H,A.label H,?_⟩
  intro K T p
  constructor
  · rintro ⟨q,e⟩ i v g
    let j : (A.image H).Idx := ⟨i,_,A.carried H i v g⟩
    let D := Marks.read (A := A.image H) q
    refine ⟨D.endMap j,D.path j,fun n s => ⟨(D.start j s).trans ?_,D.finish j s⟩⟩
    exact (congrArg (fun z => (D.old.val (B.upper i)).app (m := n) (z,s))
      (((H.eta P).val _).natural (Arrow.drop n) v).symm).trans
        (e (B.upper i) n ((P.obj _).constant v n) s)
  intro h
  have paths (j : (A.image H).Idx) :
      ∃ (b : Map K (T.obj (B.lower j.1))) (a : Map (times K (simplex 1)) (T.obj (B.upper j.1))),
        ∀ n (s : K.obj n),
          (a.app (m := n) (s,Pasting.Cylinder.const 0 n) =
            ((A.image H).marked (H.param p) j).app s) ∧
          a.app (m := n) (s,Pasting.Cylinder.const 1 n) = (T.act (B.arrow j.1)).app (b.app s) := by
    obtain ⟨i,_,v,g,rfl⟩ := j
    obtain ⟨b,a,r⟩ := h i v g
    refine ⟨b,a,fun n s => ⟨(r n s).1.trans ?_,(r n s).2⟩⟩
    exact (((H.param_place p (C.unit (B.upper i)) ((P.obj _).constant v n) s).trans
      (T.ident _)).symm).trans (congrArg (fun z => ((H.param p).val (B.upper i)).app (m := n) (z,s))
        (((H.eta P).val _).natural (Arrow.drop n) v))
  let D : (A.image H).Data K T :=
    { old := H.param p
      endMap := fun j => (paths j).choose
      path := fun j => (paths j).choose_spec.choose
      start := fun j n s => ((paths j).choose_spec.choose_spec n s).1
      finish := fun j n s => ((paths j).choose_spec.choose_spec n s).2 }
  exact ⟨D.assemble,fun x _ u s => (H.param_place p (C.unit x) u s).trans (T.ident _)⟩

end Marking
end Positive
end WeakUnits.Theta
