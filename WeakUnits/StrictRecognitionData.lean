module
public import WeakUnits.FibreInverse
public import WeakUnits.PureMapping

@[expose] public section

/-! # A single strict label has all the required fibres simultaneously on the three sites -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

local notation "G" => disk₄

structure Realizes (p : Mor U.grids.discrete (Theta.Positive.restrict (site 4) X)) : Prop where
  covers : U.labels.Covers
  point : ∀ t : U.model.O, (p.val disk₀).app (m := 0) ⟨_,U.D.point t⟩ = U.labels.point t
  edge : ∀ {a : Pair U.C} (t : Computad.Ambient.Positive a),
    (p.val disk₁).app (m := 0) ⟨_,U.D.edge t⟩ = U.labels.edge t
  diagram : ∀ {a : U.D.Boundary} (t : U.D.Diagram a),
    (p.val disk₂).app (m := 0) ⟨_,U.D.plane t⟩ = U.labels.diagram t
  change : ∀ {a : U.D.Shell} (t : U.D.changes.X a),
    (p.val disk₃).app (m := 0) ⟨_,U.D.cube t⟩ = U.labels.change t
  cell : ∀ (a : U.D.Frame), ∃ u : Pasting.Map (Pasting.discrete (U.model.four.X a)) (U.Fibre a),
    Pasting.HEquiv u ∧ ∀ m c, (u.app (m := m) c).val = (p.val G).app (m := m) (U.column a c) ∧
      (U.Fibre a).quotient.app (u.app (m := m) c) = U.labels.cell a c

theorem realizes_all : U.Realizes U.labelling :=
  ⟨U.covers,U.point_value,U.edge_value,U.diagram_value,U.change_value,
    fun a => ⟨U.sectionMap a,U.equivalent a,fun m c => ⟨rfl,U.realizes a m c⟩⟩⟩

def pureLabel := U.labelling.pull (PureSite.incl 4)

def semiLabel : Mor U.nerve (Theta.Positive.restrict (Rect.axes 4) (X.pull (Rect.rho 4).toFun)) :=
  U.labelling.pull (Rect.rho 4)

theorem agree_sites : U.pureLabel.pull (PureSite.rectangles 4) = U.semiLabel := rfl

theorem simultaneous (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) :
    ∃ (U : Representative X) (p : Mor U.grids.discrete (Theta.Positive.restrict (site 4) X)),
      U.Realizes p ∧ (U.bridge.maps (Theta.Positive.restrict (site 4) X)).edges.edge
        U.right.plain (U.left.seq p).plain := by
  let U := build f k
  exact ⟨U,U.labelling,U.realizes_all,U.solution.edge⟩

end
end Representative
end WeakUnits.Rewriting.Construction
