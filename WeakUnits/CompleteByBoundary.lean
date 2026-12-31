module
public import WeakUnits.NestedBoundaryHoms

@[expose] public section

/-! # A family is complete exactly when its fibres over all individual boundaries are complete -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
variable {T : Pre (theta n)} {B : Boundary (restrict (site n) T) Z}

theorem complete_fixed (d : B.Good (thetaSystem n)) (l : B.LiftsOver) (k : Total n T B)
    (z : Z.obj 0) : CompleteSegal (n := n) (fixed d z) := by
  refine ⟨fixed_segal d l z, k.inheritAlong d (forget d z) (fun x => ?_) (closed (site n) _)⟩
  refine ⟨fun _ _ _ e => Subtype.ext e,?_⟩
  intro m a b e
  exact ⟨⟨b,e.trans a.property⟩,rfl⟩

theorem next_fixed {X : Pre (theta (n+1))} {A : Boundary (restrict (site (n+1)) X) Z}
    (d : A.Good (thetaSystem (n+1))) (l : A.LiftsOver)
    (k : ∀ z, CompleteSegal (n := n+1) (fixed d z)) (u : A.Pair 0) :
    CompleteSegal (n := n) (fixed d.next u) := by
  have h := (k u.key).hom (first d u) (last d u)
  exact ⟨fixed_segal d.next (l.next d) u,
    Total.transfer h.complete (good h.fibrant _) (fixed_good d.next u) (flatten d u)
      (fun x => HEquiv.of_iso (fibres_iso d u x))⟩

theorem by_boundary (d : B.Good (thetaSystem n)) (l : B.LiftsOver) (v : KanObject Z) :
    Total n T B ↔ ∀ z, CompleteSegal (n := n) (fixed d z) := by
  refine ⟨complete_fixed d l,?_⟩
  intro k
  induction n generalizing Z with
  | zero => trivial
  | succ n ih =>
    refine ⟨(walking_iff d l v).mpr (fun z => (walking_axis (k z).fibrant).mpr ?_),?_⟩
    · exact ((Direct.axis_eq _).trans (Rect.Direct.complete_iff.trans
        (Rect.Prolong.Full.axis_iff (fixed_good d z)))).mpr (k z).complete.first
    exact ih d.next (l.next d) (d.tests.ends_kan v) (next_fixed d l k)

end
end WeakUnits.Theta.Positive.Outer.Axes
