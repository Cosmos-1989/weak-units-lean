module
public import WeakUnits.HorizontalReduction

@[expose] public section

/-! # The horizontal line of a Segal object and its walking-isomorphism criterion -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
theorem line_core (n : Nat) (x : (theta 1).Obj) :
    ((horizontalLine (theta n)).representable x).Takes
      (((thetaSystem 1).core x).pull (horizontalLine (theta n)).r)
      ((thetaSystem (n+1)).core ((horizontalLine (theta n)).i.obj x)) := by
  let H : Reduction (theta (n+1)) (theta 1) := horizontalLine (theta n)
  intro y f
  change (theta 1).hom (H.r.obj y) x at f
  change (thetaSystem 1).globe ((thetaSystem 1).image f) ↔
    (thetaSystem (n+1)).globe ((thetaSystem (n+1)).image (H.toHigher f))
  have a : (thetaSystem (n+1)).image (H.toHigher f) = H.i.obj ((thetaSystem 1).image f) :=
    horizontal_image n f
  rw [a]
  exact and_congr Iff.rfl (iff_of_true (fun _ => trivial) (fun _ => terminal_globe n))

variable {T : Pre (theta (n+1))}

theorem segal_line (k : SegalFibrant (thetaSystem (n+1)) T) :
    SegalFibrant (thetaSystem 1) (line (C := theta n) T) := by
  let H : Reduction (theta (n+1)) (theta 1) := horizontalLine (theta n)
  refine ⟨H.restrict_injective k.injective,fun x => (exact_mapping _).mp ?_⟩
  apply (H.exact_iff (T := T) (Site.top _)).mp
  exact (H.representable x).exact (line_core n x)
    (H.representable x).takes_full (k.locality _)

theorem axis_line (X : Pre (wreath C)) : Direct.Axis (C := theta 0) (line X) ↔ Direct.Axis X := by
  have e {m n} (f : Arrow m n) : Direct.face (line X) f = Direct.face X f :=
    congrArg (fun g => X.act (x := horizontal C m) (y := horizontal C n) g)
      (horizontal_ext rfl)
  unfold Direct.Axis
  simp only [e]
  rfl

end
end WeakUnits.Theta.Positive.Outer.Axes
