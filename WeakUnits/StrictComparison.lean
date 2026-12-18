module
public import WeakUnits.RelativeTrack
public import WeakUnits.RectangularComparison
public import WeakUnits.PositiveNormalForms

@[expose] public section

/-! # Strict positive labels extending the given comparison on the entire lower skeleton -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

theorem positive_lower (n : Nat) {x y : (theta n).Obj} {a : (theta n).hom x y}
    (h : (site n).has a) (l : (height n).low y) : (height n).low x := by
  induction n with
  | zero => exact l
  | succ n ih =>
    intro i
    obtain ⟨j,v⟩ := Increasing.hits h.1 i
    exact ih (h.2 i j v) (l j)

theorem lower_iso : Theta.Positive.Descent.Lower U.left (height 4).low where
  down := positive_lower 4
  one _ := U.unique
  onto x _ n v := by
    obtain ⟨h⟩ := Pasting.TrivialFibration.contracts (U.weak x)
    exact ⟨h.sectionMap.app v,h.right v⟩

def solution : Theta.Positive.Descent.Solution U.left (height 4).low U.right :=
  Classical.choice (Theta.Positive.Descent.solve U.lower_iso
    (fun x => Pasting.HEquiv.of_trivial (U.weak x))
    ((Forms.thetaForms 4).restrict_fibrant U.fibrant.injective) U.right)

def labelling : Mor U.grids.discrete (Theta.Positive.restrict (site 4) X) := U.solution.map

theorem fixed_label (l : (height 4).low x) (t : (U.bridge.obj x).obj m) :
    (U.labelling.val x).app ((U.left.val x).app t) = (U.right.val x).app t :=
  U.solution.fixed l t

theorem value (l : (height 4).low x) (p : U.grids.Grid x) (v : V X x) (h : U.Corresponds p.val v) :
    (U.labelling.val x).app (m := 0) p = v := by
  obtain ⟨q,g,e⟩ := h
  have eq : (U.left.val x).app q = p := Subtype.ext g
  exact (congrArg ((U.labelling.val x).app (m := 0)) eq.symm).trans ((U.fixed_label l q).trans e)

theorem point_value (t : U.model.O) :
    (U.labelling.val disk₀).app (m := 0) ⟨_,U.D.point t⟩ = U.labels.point t :=
  U.value Tower.low₀ _ _ (U.agrees₀ t)

theorem edge_value {a : Pair U.C} (t : Computad.Ambient.Positive a) :
    (U.labelling.val disk₁).app (m := 0) ⟨_,U.D.edge t⟩ = U.labels.edge t :=
  U.value Tower.low₁ _ _ (U.agrees₁ t)

theorem diagram_value {a : U.D.Boundary} (t : U.D.Diagram a) :
    (U.labelling.val disk₂).app (m := 0) ⟨_,U.D.plane t⟩ = U.labels.diagram t :=
  U.value Tower.low₂ _ _ (U.agrees₂ t)

theorem change_value {a : U.D.Shell} (t : U.D.changes.X a) :
    (U.labelling.val disk₃).app (m := 0) ⟨_,U.D.cube t⟩ = U.labels.change t :=
  U.value Tower.low₃ _ _ (U.agrees₃ t)

end
end Representative
end WeakUnits.Rewriting.Construction
