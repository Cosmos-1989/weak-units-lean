module
public import Geometry.LambdaComparison

@[expose] public section

/-! # A natural span of equivalences with strictly coincident induced labels -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
variable {n : ℕ} {X Y : Full (theta n)} {P Q : Positive.Space (site n)}
    (A : Marking (globes n) P) (k : Complete X)
    (p : Mor P (restrict (site n) (read X))) (h : (A.valid (read X)).has p.plain)

theorem zigzag (w : Realization.Presents A p h) :
    pointwise _ (unit X) ∧ pointwise _ (link A k p h) ∧
    (label A).seq (Positive.arrow (site n) (readMap (link A k p h))) =
      p.seq (Positive.arrow (site n) (readMap (unit X))) :=
  ⟨local_unit X k,(link_test A k p h).mpr w,same_labels A k p h⟩

theorem preserves_top (k : Complete X) : Truncated (obj X) ↔ Truncated X := by
  have t := (Presented.topTheta n).invariant (unit X) k.1 (full (allMarks X)).1 (local_unit X k)
  exact ⟨fun w => (t.mpr ⟨full (allMarks X),w⟩).2,fun w => (t.mp ⟨k,w⟩).2⟩

variable {A} {D : Marking (globes n) Q}
    (l : Complete Y) (q : Mor Q (restrict (site n) (read Y)))
    (g : (D.valid (read Y)).has q.plain) (a : Marking.Hom A D) (f : X ⟶ Y)

theorem natural_link (d : p.seq (Positive.arrow (site n) (readMap f)) = a.map.seq q) :
    link A k p h ≫ onMap f = send a ≫ link D l q g :=
  (compose (flat A k p h) (Outer.GlobeInverse.lift (readMap f))).symm.trans
    ((congrArg arrow (Realization.Lambda.flat_square (A := A) (B := D)
      ((complete_iff _).mp k) p h ((complete_iff _).mp l) q g a (readMap f) d)).trans
        (compose (a.send (Forms.thetaForms n)) (flat D l q g)))

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
