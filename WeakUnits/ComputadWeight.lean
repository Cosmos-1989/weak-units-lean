module
public import WeakUnits.WeightInert
public import WeakUnits.Total

@[expose] public section

/-! # Strict decrease on every proper embedded subpasting -/
namespace WeakUnits.Rewriting
open Theta Theta.Site Interval Stack Strict3 Collapse
variable {P : Rules} {Z : Three P}

theorem plane_score {X Y : Stack.Board} {q : Label (free P).stack Y} {f : Hom X Y}
    (h : Nondegenerate (Support.thetaSystem 2) (planeNerve P) (x := Y) q)
    (u : (Support.thetaSystem 2).inert f) :
    (planeWeight (q.pull f).base.total).Test (planeWeight q.base.total)
      ((Support.thetaSystem 2).active f) := by
  have r := (Label.reduced (planeLength P).directed (p := q)).mp h
  apply Label.score (planeLength P).middle (outerPlane P) _ r.1 r.2 u
  intro x y t
  change (Weight.mk 0 (Cell.count x) 0).lt ⟨0,Cell.count y,0⟩ at t
  change (planeWeight x).lt (planeWeight y)
  simp only [Weight.lt] at t
  have k : Cell.count x < Cell.count y := by omega
  exact .inr (.inl ⟨rfl,k⟩)

theorem inside_score {X Y : Stack.Board} {q : (strict Z).Inside Y} {f : Hom X Y}
    (h : q.base.Positive) (k : ∀ i, (q.string i).Positive)
    (u : (Support.thetaSystem 2).inert f) :
    (spaceWeight (q.pull f).base.total).Test (spaceWeight q.base.total)
      ((Support.thetaSystem 2).active f) := by
  have s : ∀ x y : Cell3 Z, ((topLength Z).top.score x).lt ((topLength Z).top.score y) →
      ((middleSpace Z).score x).lt ((middleSpace Z).score y) := by
    intro x y g
    change (Weight.mk x.count 0 0).lt ⟨y.count,0,0⟩ at g
    change (insideWeight x).lt (insideWeight y)
    simp only [Weight.lt,insideWeight] at *
    omega
  rcases Label.score (topLength Z).top (middleSpace Z) s h k u with e|⟨_,a⟩
  · left
    change (insideWeight (q.pull f).base.total).lt (insideWeight q.base.total) at e
    simp only [Weight.lt,insideWeight,spaceWeight] at *
    omega
  exact .inr ⟨congrArg spaceWeight (q.principal a),a⟩

theorem space_score {X Y : Roof} {q : (strict Z).Sheet Y} {f : Hom X Y}
    (h : q.Positive) (u : (Support.thetaSystem 3).inert f) :
    (spaceWeight (q.pull f).principal).Test (spaceWeight q.principal)
      ((Support.thetaSystem 3).active f) := by
  refine (outerSpace Z).inert (q := q.down.base) (p := (q.pull f).down.base)
    (P := fun i j a => (Support.thetaSystem 2).active (f.inner i j a)) h.1 u.1 ?_
  intro i j a
  erw [Label.base_edge,Label.base_edge]
  change (spaceWeight ((q.pull f).side i).base.total).Test
    (spaceWeight (q.side j).base.total) _
  have r : (q.pull f).side i = (q.side j).pull (f.inner i j a) := q.inert_col u.1 a
  erw [r]
  exact inside_score (Z := Z) (q := q.side j) (h.2.1 _) (h.2.2 _) (u.2 _ _ _)

namespace Computad
variable {C : Computad Z}

theorem decrease₂ {X Y : Stack.Board} (q : C.Face₂ Y) {f : Hom X Y}
    (h : Nondegenerate (Support.thetaSystem 2) C.nerve₂ (x := Y) q)
    (u : (Support.thetaSystem 2).inert f)
    (v : (Support.thetaSystem 2).size X < (Support.thetaSystem 2).size Y) :
    (planeWeight (q.panel.pull f).base.total).lt (planeWeight q.panel.base.total) :=
  (plane_score (q := q.panel) (f := f) ((Enriched.Boundary.Based.nondegenerate
    (thetaClosed 1) (p := q)).mp h) u).strict ((Support.thetaSystem 2).not_active u v)

theorem decrease₃ {X Y : Roof} (q : C.Face₃ Y) {f : Hom X Y}
    (h : Nondegenerate (Support.thetaSystem 3) C.nerve₃ (x := Y) q)
    (u : (Support.thetaSystem 3).inert f)
    (v : (Support.thetaSystem 3).size X < (Support.thetaSystem 3).size Y) :
    (spaceWeight (q.sheet.pull f).principal).lt (spaceWeight q.sheet.principal) :=
  (space_score (q := q.sheet) (f := f) (space_positive.mp
    ((Enriched.Boundary.Based.nondegenerate (thetaClosed 2) (p := q)).mp h)) u).strict
      ((Support.thetaSystem 3).not_active u v)

end Computad
end WeakUnits.Rewriting
