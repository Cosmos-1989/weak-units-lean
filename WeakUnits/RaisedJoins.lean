module
public import WeakUnits.RaisedEdges
public import WeakUnits.AllSubdomains

@[expose] public section

/-! # Existence of extensions with a prescribed restriction in both coordinates -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Site.PathRestriction
variable {C D E : Cat} {V : Pre C} {T : Pre D} {R : Pre E}
    {X : SetPre C} {Y : SetPre D} {Z : SetPre E}
    {A B : Part X}

open Pasting.Arc (atEnd Joins)
namespace Domains
variable (F : Domains X V Y T) (i : Below A B)
    (g : (space A V).obj 1) (x y : (space (Site.full X) V).obj 0)
theorem joins :
    Joins (select T (F.mono i)) ((F.compare A).to.app g)
      (onPart (F.part B) (F.total.to.app x)) (onPart (F.part B) (F.total.to.app y)) ↔
    Joins (select V i) g (onPart B x) (onPart B y) := by
  rw [← F.on_part,← F.on_part]
  refine ⟨?_, Joins.map _ _ (F.square i).symm⟩
  rintro ⟨s,e,f,h⟩
  obtain ⟨t,rfl⟩ := (F.compare B).onto 1 s
  refine ⟨t,(F.compare B).one 0 ?_,(F.compare B).one 0 ?_,(F.compare A).one 1 ?_⟩
  · exact (Pasting.Arc.natural _ _ 0).trans e
  · exact (Pasting.Arc.natural _ _ 1).trans f
  · exact (congrArg (fun k => Pasting.Map.app k t) (F.square i)).trans h
end Domains

end
end WeakUnits.Theta.Positive.PureSite.Extension
