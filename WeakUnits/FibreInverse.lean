module
public import WeakUnits.ComparisonFibre

@[expose] public section

/-! # The top comparison induces the prescribed bijection on components -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

variable (a : U.D.Frame)
local notation "G" => disk₄

def contract : Pasting.Homotopy (Pasting.identity (U.Fibre a))
    ((U.classMap a).thenMap (U.sectionMap a)) where
  run s u := ⟨_,U.on_fibre a s u⟩
  natural := by
    intro m n v s u
    exact Subtype.ext ((congrArg (fun t => (U.solution.hom G).run t (v.comp u))
      ((U.into a).natural v s)).trans ((U.solution.hom G).natural v _ _))
  start s := Subtype.ext (((U.solution.hom G).start _).trans (U.right_into a s))
  finish := by
    intro n s
    exact Subtype.ext (((U.solution.hom G).finish _).trans
      (congrArg ((U.labelling.val G).app (m := n)) (Subtype.ext (U.left_into a s))))

theorem realizes (m) (c : U.model.four.X a) :
    (U.Fibre a).quotient.app ((U.sectionMap a).app (m := m) c) = U.labels.cell a c := by
  obtain ⟨s,e⟩ := (U.Fibre a).quotient_onto m (U.labels.cell a c)
  have l : (U.classMap a).app s = c :=
    (congrArg (U.realize a) e).trans (U.realize_component a c)
  exact (congrArg (fun z => (U.Fibre a).quotient.app ((U.sectionMap a).app (m := m) z))
    l.symm).trans (((U.contract a).same s).symm.trans e)

theorem realizes_vertex (c : U.model.four.X a) :
    (U.Fibre a).cls ((U.sectionMap a).app (m := 0) c) = U.labels.cell a c :=
  ((U.Fibre a).quotient_zero _).symm.trans (U.realizes a 0 c)

theorem retract (m) (c : U.model.four.X a) :
    (U.classMap a).app ((U.sectionMap a).app (m := m) c) = c :=
  (congrArg (U.realize a) (U.realizes a m c)).trans (U.realize_component a c)

theorem equivalent : Pasting.HEquiv (U.sectionMap a) :=
  ⟨U.classMap a,.of_eq (Pasting.Map.ext fun c => U.retract a _ c),.symm (.step (U.contract a))⟩

end
end Representative
end WeakUnits.Rewriting.Construction
