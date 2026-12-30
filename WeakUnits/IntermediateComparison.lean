module
public import WeakUnits.IntermediatePullback

@[expose] public section

/-! # Identification of the two pullback projections as restriction maps -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}
open Diagram.Base (constants)
open Pasting.Fork (obj last pair alongLeft)
variable (S : Stage B) (d : Problem B T U)

theorem restrict_lower (q : ((resolution S.domain).maps T).obj n) :
    (restrict S T).app (((Replacements.simplify S.old).into T).app q) =
      (previousMap S.old T).app q := by
  apply Label.ext
  intro x s h
  exact congrArg (fun t : Entry S.domain x n => (q.val x).app (t,Arrow.ident _))
    (Entry.old_ext rfl (S.old _ h))

def toIntermediate : Map (S.resolved d) (choices S d) :=
  Pasting.Fillers.OverInclusion.extend (d.given.post (resolve S.domain T)) d.base (restrict_lower S)

theorem intermediate_cone :
    (toIntermediate S d).thenMap (unpack S d) =
      (S.unpackResolved d).thenMap (S.based d).underlying := rfl

theorem restrict_first :
    (pullbackIso S d).to.thenMap (Pasting.Fork.first _ _) = toIntermediate S d := by
  apply Map.ext
  intro n a
  exact pack_unpack ((toIntermediate S d).app a)

theorem restrict_last :
    (pullbackIso S d).to.thenMap (last _ _) =
      (S.unpackResolved d).thenMap (S.based d).limit.proj := rfl

theorem strict_comparison :
    (S.replaceSolutions d).thenMap (pullbackIso S d).to = assembleSolution S d := by
  apply Map.ext
  intro n a
  exact Pasting.Fork.Pair.ext
    (congrArg (fun f => Map.app f ((S.replaceSolutions d).app a)) (restrict_first S d))
    (Subtype.ext (Map.ext fun z => (T.obj _).ident _))

end Stage.Intermediate

end WeakUnits.Theta.Attachment
