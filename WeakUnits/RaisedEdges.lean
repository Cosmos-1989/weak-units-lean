module
public import WeakUnits.HeightTotal
public import WeakUnits.TransportGraph

@[expose] public section

/-! # A prescribed path extends over the same subpresheaf on either site -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Site.PathRestriction
variable {C D E : Cat} {V : Pre C} {T : Pre D} {R : Pre E}
    {X : SetPre C} {Y : SetPre D} {Z : SetPre E}
    {A B : Part X}

open Pasting.Arc (atEnd Joins)
namespace Domains
variable (F : Domains X V Y T)
variable (g : (space A V).obj 1) (x y : (space (Site.full X) V).obj 0)

abbrev onPart (B : Part X) (x : (space (Site.full X) V).obj 0) :=
  (select V (top B)).app x

theorem on_part (A : Part X) (x : (space (Site.full X) V).obj 0) :
    (F.compare A).to.app (onPart A x) = onPart (F.part A) (F.total.to.app x) :=
  congrArg (fun f => Pasting.Map.app f x) (F.commutes rfl F.full (top A) (top _))

theorem at_end (i : Fin 2) :
    onPart (F.part A) (F.total.to.app x) = atEnd ((F.compare A).to.app g) i ↔
      onPart A x = atEnd g i := by
  rw [← F.on_part,← Pasting.Arc.natural]
  exact ⟨fun e => (F.compare A).one _ e,fun e => congrArg _ e⟩

theorem old_path (i : Below A B) {g h : (space B V).obj 1} :
    (select T (F.mono i)).app ((F.compare B).to.app g) =
      (select T (F.mono i)).app ((F.compare B).to.app h) ↔
    (select V i).app g = (select V i).app h := by
  have a (t : (space B V).obj 1) : (F.compare A).to.app ((select V i).app t) =
      (select T (F.mono i)).app ((F.compare B).to.app t) :=
    congrArg (fun f => Pasting.Map.app f t) (F.square i)
  rw [← a,← a]
  exact ⟨fun e => (F.compare A).one _ e,fun e => congrArg _ e⟩

end Domains

end
end WeakUnits.Theta.Positive.PureSite.Extension
