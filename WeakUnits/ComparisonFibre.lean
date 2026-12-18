module
public import WeakUnits.StrictComparison

@[expose] public section

/-! # The descended label restricts to a section on every prescribed top-cell fibre -/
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
open Pasting (Arrow Homotopy Map)

theorem allowed_face (e : Bool) : (site 4).has ((topRim 3).face e) :=
  inert_mem 4 _ ((topRim 3).embedded _)

def column (a : U.D.Frame) (t : U.model.four.X a) : U.grids.Grid G :=
  ⟨U.D.tile t,U.D.tile_mem t⟩

theorem column_side (c : U.model.four.X a) (e) :
    U.grids.along ((topRim 3).face e) (allowed_face e) (U.column a c) =
      ⟨_,U.D.cube (U.D.flank a e)⟩ :=
  Subtype.ext (U.D.tile_face c e)

theorem top_boundary (c : U.model.four.X a) (m) (e) :
    (X.act ((topRim 3).face e)).app ((U.labelling.val G).app (m := m) (U.column a c)) =
      (X.obj disk₃).constant ((U.boundary a).side e) m := by
  refine (U.labelling.natural _ (allowed_face e) (n := m) (U.column a c)).symm.trans ?_
  refine (congrArg ((U.labelling.val disk₃).app (m := m)) (U.column_side a c e)).trans ?_
  refine ((U.labelling.val disk₃).natural (Arrow.drop m) ⟨_,U.D.cube (U.D.flank a e)⟩).trans ?_
  exact congrArg ((X.obj disk₃).act (Arrow.drop m))
    ((U.change_value (U.D.flank a e)).trans (U.boundary_side a e).symm)

def sectionMap : Map (Pasting.discrete (U.model.four.X a)) (U.Fibre a) where
  app t := ⟨_,U.top_boundary a t _⟩
  natural u t := Subtype.ext ((U.labelling.val G).natural u (U.column a t))

def classMap : Map (U.Fibre a) (Pasting.discrete (U.model.four.X a)) where
  app t := U.realize a ((U.Fibre a).quotient.app t)
  natural u t := congrArg (U.realize a) ((U.Fibre a).quotient.natural u t)

theorem on_fibre (s : (U.Fibre a).obj m) (v : Arrow m 1) (e) :
    (X.act ((topRim 3).face e)).app ((U.solution.hom G).run ((U.into a).app s) v) =
      (X.obj disk₃).constant ((U.boundary a).side e) m := by
  refine (U.solution.natural _ (allowed_face e) ((U.into a).app s) v).symm.trans ?_
  refine (U.solution.relative Tower.low₃ _ v).trans ?_
  exact (U.right.natural _ (allowed_face e) ((U.into a).app s)).trans
    ((congrArg (X.act _).app (U.right_into a s)).trans (s.property e))

end
end Representative
end WeakUnits.Rewriting.Construction
