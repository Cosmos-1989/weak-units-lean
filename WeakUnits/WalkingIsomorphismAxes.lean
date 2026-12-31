module
public import WeakUnits.WalkingOnFibres

@[expose] public section

/-! # Rezk completeness in every dimension, tested on walking isomorphisms over fixed boundaries -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
theorem over_suspension {X : Pre (wreath C)} {W : Wide C}
    (B : Boundary (restrict W.step X) Z) :
    OverBase (X := under X) (suspended (W := W) B) :=
  fun f t => endpoint_natural B (f := f) t

/-- Each suspension replaces the boundary by two parallel cells over the
same old boundary. All maps in the horizontal simplex category are retained. -/
def EveryAxis : ∀ (n : Nat) (T : Pre (theta n)) {Z : Simp}
    (B : Boundary (restrict (site n) T) Z), OverBase B → Prop
  | 0, _, _, _, _ => True
  | n+1, T, _, B, e =>
    (∀ z, Walking (C := theta n) (atBoundary B e z)) ∧
      EveryAxis n (under T) (suspended (W := site n) B) (over_suspension B)

theorem all_axes {T : Pre (theta n)} {B : Boundary (restrict (site n) T) Z}
    (d : B.Good (thetaSystem n)) (l : B.LiftsOver) (k : KanObject Z) :
    Total n T B ↔ EveryAxis n T B d.allMaps := by
  induction n generalizing Z with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact and_congr (walking_iff d l k)
      (ih d.next (l.next d) (d.tests.ends_kan k))

def WalkingAxes (T : Pre (theta n)) : Prop :=
  EveryAxis n T (closed (site n) T) (fun _ _ => rfl)

theorem complete_iff (T : Pre (theta n)) :
    CompleteSegal T ↔ Direct.Segal T ∧ WalkingAxes T := by
  rw [Direct.segal_iff]
  exact ⟨fun h => ⟨h.fibrant,(all_axes (good h.fibrant _) (over_closed h.fibrant.injective _)
    (Pasting.discrete_kan _)).mp h.complete⟩,fun h =>
      ⟨h.1,(all_axes (good h.1 _) (over_closed h.1.injective _)
        (Pasting.discrete_kan _)).mpr h.2⟩⟩

end
end WeakUnits.Theta.Positive.Outer.Axes
