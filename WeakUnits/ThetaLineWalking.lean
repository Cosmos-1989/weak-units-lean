module
public import WeakUnits.ThetaWalkingTriangles

@[expose] public section

/-! # Passing from Θ₁ completeness to the walking-isomorphism test -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (Theta.wreath (theta 0))}

open Theta.Support (thetaSystem)
open Theta.Positive.Outer (one dom arr ob tri dom_one)
open TupleFrame (enlarge leave)
open Pasting.Degeneracy (inject)

open Theta.Positive (site)
open Theta.Positive.Boundary (closed)
open Theta.Positive.Outer (Tri cod legMap Inverse CompleteSegal)
open Theta.Strings (leg)
open Pasting.Arc (Rel)

open MG (units)
open MG.Pin (arrow)

theorem arrow_vertex (d : CompleteSegal (n := 1) S)
    (x : (MapSpace CSS.walking (high S)).pt () 0) :
    MG.Weak (high S) ((arrow (high S)).app x) := by
  let j : Hom CSS.walking (prod CSS.walking (Kan.simplex MG.obj 0)) :=
    ⟨fun y => (y,Op.drop _,Delta.drop _),fun _ _ _ => rfl⟩
  have e : (arrow (high S)).app x = (j.comp x).app (p := MG.edge) (k := 0) id :=
    congrArg x.app (Prod.ext MG.Universal.readWalk (Prod.ext rfl (Delta.to_zero _)))
  rw [e]
  exact (weak_iff (S := S)).mpr
    (d.complete.first.contains _ (Walk.edge ((j.comp x).comp (leave _))))

theorem walking_lands (d : CompleteSegal (n := 1) S) :
    Lands (units (high S)) (arrow (high S)) := by
  intro p k x
  apply MG.units_closed (high S) (Delta.point 0)
  rw [← (arrow (high S)).nat]
  exact MG.units_iff.mpr (arrow_vertex d _)

theorem high_complete (d : CompleteSegal (n := 1) S) : CSS.Complete (high S) :=
  MG.walking_complete (spinal d.fibrant) (walking_lands d)
    ((saturated_iff d.fibrant).mpr d.complete.first.test).invertible

theorem small_complete (d : CompleteSegal (n := 1) S) : Complete (read S) :=
  retract_complete (TupleFrame.enter _) (leave _) rfl ((large _).mp (high_complete d))

end Line

end
end WeakUnits.Rezk.Kan.Basis
