module
public import WeakUnits.ReplacementColumns
public import WeakUnits.PureBinaryPorts

@[expose] public section

/-! # The new three-cell positions are the old two-cell ports under thickening -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat}


namespace Thicken
open Collapse.Wreath

variable (s : (cat 2).Obj) (i : Fin s.val.len) (j : Fin (s.val.slot i).len)

def position₂ : (theta 2).hom (topGlobe 2).obj s.val :=
  edge (X := s.val) i (column (s.val.slot i) j)

theorem inert_position : (Support.thetaSystem 2).inert (position₂ s i j) :=
  edge_inert (S := Support.thetaSystem 1) (X := s.val) (j := i)
    (edge_inert (S := Support.thetaSystem 0) (X := s.val.slot i) (j := j)
      ((Support.thetaSystem 0).inert_id _))

def atPort : Port (n := 2) (some s) :=
  ⟨⟨position₂ s i j,inert_mem 2 _ (inert_position s i j)⟩,inert_position s i j⟩

theorem raise_column (t : Shape (theta 0)) (k : Fin t.len) :
    (raise 1).map (column t k) = column ((raise 1).obj t) k := by
  refine Hom.ext rfl ?_
  intro a b u v
  obtain rfl := edge_unique k v
  rfl

theorem raised_position : (raise 2).map (position₂ s i j) = position s.val i j := by
  unfold position innerColumn outerColumn
  erw [up_column]
  refine Hom.ext rfl ?_
  intro a b u v
  obtain rfl := edge_unique i v
  exact raise_column _ _

theorem restrict_port {Y : Pre (siteCat 3)} {m}
    (t : (Y.obj (some ((index 2).obj s))).obj m) :
    ((raised Y).act (atPort s i j).val).app t = (Y.act (spot s i j)).app t :=
  congrArg (fun f : (siteCat 3).hom (Fold.large Fold.Top.three) (some ((index 2).obj s)) =>
    (Y.act f).app t) (Subtype.ext (raised_position s i j))

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
