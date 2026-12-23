module
public import WeakUnits.FibrewiseEvaluation
public import WeakUnits.Obstruction
public import WeakUnits.HeadPullback

@[expose] public section

/-! # Evaluation of a discrete or zero-truncated constant diagram on a connected category -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n k m : Nat}

namespace Diagram.Base
open Pasting.Fillers
variable {X Y Z : Simp} {P : Diagram J}

variable {D : Type}

theorem discrete_edge (f : J.Hom a b) (t : (fixedBase J (discrete D)).limit.obj n) :
    ((fixedBase J (discrete D)).eval a).app t =
      ((fixedBase J (discrete D)).eval b).app t := by
  let i := identity (discrete D)
  have h := ((fixedBase J (discrete D)).transfer f).same t
  exact (i.descend_eq _).symm.trans ((congrArg i.descend h).trans (i.descend_eq _))

theorem discrete_route (q : Obstruction.Route J.Hom a b)
    (t : (fixedBase J (discrete D)).limit.obj n) :
    ((fixedBase J (discrete D)).eval a).app t =
      ((fixedBase J (discrete D)).eval b).app t := by
  induction q with
  | start => rfl
  | next q f h => exact h.trans (discrete_edge f t)
  | prev q f h => exact h.trans (discrete_edge f t).symm

def discreteIso (h : Obstruction.Connected J.Hom a) (D : Type) :
    SimpIso (discrete D) (fixedBase J (discrete D)).limit where
  to := uniform _ _
  inv := (fixedBase J (discrete D)).eval a
  left _ := rfl
  right t := Cone.ext fun p v => (discrete_route (Classical.choice (h p.first)) t).trans
    (start_val t p v).symm

def constChange (J : Category.{0,0}) (f : Map X Y) :
    NatMap (fixedBase J X) (fixedBase J Y) := ⟨fun _ => f,fun _ _ => rfl⟩

theorem uniform_square (J : Category.{0,0}) (f : Map X Y) :
    (uniform J X).thenMap (constChange J f).onLimit = f.thenMap (uniform J Y) :=
  Map.ext fun t => Cone.ext fun _ v => f.natural v t

theorem uniform_truncated (h : Obstruction.Connected J.Hom a) (d : Truncated Z) :
    HEquiv (uniform J Z) := by
  apply HEquiv.cancel_right (.of_trivial ((constChange J Z.quotient).trivial (fun _ => d)))
  rw [uniform_square]
  exact (HEquiv.of_trivial d).comp (.of_iso (discreteIso h _))

theorem limit_acyclic (u : ∀ a, Acyclic (P.obj a)) : Acyclic P.limit := by
  let v : NatMap P (fixedBase J (discrete Unit)) :=
    ⟨fun _ => terminate _,fun _ _ => rfl⟩
  have k : Acyclic (fixedBase J (discrete Unit)).limit := by
    intro L W b
    exact ⟨(terminate L).thenMap (uniform _ _),fun _ _ => Cone.ext fun _ _ => rfl⟩
  intro L W
  exact Acyclic.pull k (v.trivial (fun a => Acyclic.trivial (u a))) W
end Diagram.Base
end WeakUnits.Bar
