module
public import WeakUnits.RelativeFillerEquivalence
public import WeakUnits.StageObstruction

@[expose] public section

/-! # Strict solutions and solutions on the relative simplicial replacement -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
variable {S : Stage B} {d : Problem B T U}

theorem resolve_mono (D : Part P) (T : Pre C) (n : Nat) :
    Function.Injective (@(resolve D T).app n) := by
  intro a b e
  apply Label.ext
  intro x v _
  let t := (center D x).app (m := n) v
  have h := congrArg (fun q : ((resolution D).maps T).obj n =>
    (q.val x).app (m := n) (t,Arrow.ident n)) e
  exact ((T.obj x).ident _).symm.trans (h.trans ((T.obj x).ident _))

abbrev resolved (S : Stage B) (d : Problem B T U) :=
  Pasting.Fillers.space (previousMap S.old T) (d.given.post (resolve S.domain T)) d.base

def replaceSolutions (S : Stage B) (d : Problem B T U) :
    Map d.solutions (S.resolved d) :=
  Pasting.Fillers.OverInclusion.extend d.given d.base (previous_resolve S.old)

theorem replace_equiv (S : Stage B) (d : Problem B T U) (h : InjectiveFibrant T) :
    HEquiv (S.replaceSolutions d) :=
  Pasting.Fillers.OverInclusion.equivalence _ _ (previous_resolve S.old)
    (resolve_mono _ _) (resolve_equiv _ h) (select_fib h _) (previous_kan _ h)

end Stage
end WeakUnits.Theta.Attachment
