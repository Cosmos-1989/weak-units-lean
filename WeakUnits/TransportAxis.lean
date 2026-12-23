module
public import WeakUnits.AxisCompleteness

@[expose] public section

/-! # Invariance of the outer completeness test and recognition of the extension -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Full

open Unital.Extension.Pin (unital_spine)
variable {Y Z : Pre (delta C)}

open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (inject_iff image_iff image_zero complete_iff)
open Outer (ob arr dom cod one dom_one Complete)
open Outer.Action (sideAt pattern pattern_iff)
variable {X : Pre (wreath C)} {A : Boundary (restrict W.step X) K} {S : Support C}

variable (p : Transform Y Z)
theorem axis_natural {m : Nat} (t : (axis Y 0).obj m) :
    (p.val (1,C.pt)).app ((identityAt Y).app t) =
      (identityAt Z).app ((p.val (0,C.pt)).app t) :=
  p.natural (x := (1,C.pt)) (y := (0,C.pt)) (Pasting.Graph.collapse 1,C.unit C.pt) t

variable (w : ∀ t, HEquiv (p.val t))
include w

theorem axis_transport : AxisComplete Y ↔ AxisComplete Z := by
  have e := inject_iff (f := identityAt Y) (g := identityAt Z) (axis_natural p) (w _) (w _)
  have v {s : (axis Y 3).obj 0} {t : (axis Z 3).obj 0}
      (u : (axis Z 3).cls ((p.val (3,C.pt)).app s) = (axis Z 3).cls t)
      (i j : Nat) (b : i ≤ j) (c : j ≤ 3) :
      (identityAt Y).saturation.has ((side Y i j b c).app s) ↔
        (identityAt Z).saturation.has ((side Z i j b c).app t) := by
    have r : (axis Z 1).cls ((p.val (1,C.pt)).app ((side Y i j b c).app s)) =
        (axis Z 1).cls ((side Z i j b c).app t) :=
      (congrArg (axis Z 1).cls (p.natural (x := (1,C.pt)) (y := (3,C.pt)) (endpoints i j b c,C.unit C.pt) s)).trans
        (congrArg (side Z i j b c).components u)
    rw [← image_iff (f := identityAt Y) (g := identityAt Z) (axis_natural p)
      (w _) (w _),image_zero,image_zero,r]
  constructor
  · intro g
    refine ⟨e.mp g.test,?_⟩
    intro t l r
    obtain ⟨s,u⟩ := (w (3,C.pt)).onto t
    exact (v u 1 2 _ _).mp (g.contains s ((v u 0 2 _ _).mpr l) ((v u 1 3 _ _).mpr r))
  intro g
  refine ⟨e.mpr g.test,?_⟩
  intro s l r
  have u := v (s := s) (t := (p.val (3,C.pt)).app s) rfl
  exact (u 1 2 _ _).mpr (g.contains _ ((u 0 2 _ _).mp l) ((u 1 3 _ _).mp r))

omit w in
theorem Regular.complete {Y : Pre (delta (theta n))} (k : Regular Y)
    (g : Outer.CompleteSegal (bead Y)) (r : AxisComplete Y) :
    Outer.CompleteSegal (n := n+1) (recover Y) := by
  have s := k.segal_fibrant g
  have a := (axis_transport (εfull Y) k.counit).mpr r
  exact ⟨s,(axis_iff (W := site n) (S := Support.thetaSystem n)
    (Boundary.good s (site (n+1)))).mp a,k.inner_complete g⟩


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
