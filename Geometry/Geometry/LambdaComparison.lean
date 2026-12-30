module
public import Geometry.MarkAllEquivalences

@[expose] public section

/-! # The marked adjoint induces the comparison to the all-equivalences cylinder -/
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

def flat : Marks.Hom (marks A) (allMarks X) :=
  Realization.Lambda.flat A ((complete_iff _).mp k) p h

def link : completed A ⟶ obj X := arrow (flat A k p h)

theorem adjoint :
    MarkedCompletion.unit A ≫ link A k p h =
      transform ((Forms.thetaForms n).extend p) ≫ (recover X).hom ≫ unit X := by
  rw [unit,Iso.hom_inv_id_assoc]
  exact along (flat A k p h)

theorem same_labels :
    (label A).seq (Positive.arrow (site n) (readMap (link A k p h))) =
      p.seq (Positive.arrow (site n) (readMap (unit X))) := by
  have d := congrArg (fun f : simplicial ((Forms.thetaForms n).lan P) ⟶ obj X =>
    ((Forms.thetaForms n).eta P).seq
    (Positive.arrow (site n) (readMap f))) (adjoint A k p h)
  rw [← unit_label]
  exact d.trans (congrArg (fun f => f.seq (Positive.arrow (site n) (readMap (unit X))))
    ((Forms.thetaForms n).back_extend p))

theorem displayed :
    link A k p h ≫ (display (allMarks X)).hom =
      (iso A).hom ≫ transform (Realization.Lambda.link A ((complete_iff _).mp k) p h) :=
  on_arrow (flat A k p h)

theorem link_test : pointwise _ (link A k p h) ↔ Realization.Presents A p h := by
  rw [pointwise_fibrant _ (fixed A) (full (allMarks X)).1,
    ← Realization.Lambda.push_test A ((complete_iff _).mp k)]
  have t (x : (theta n).Obj) :=
    congrArg (fun f => (readMap f).val x) (displayed A k p h)
  constructor
  · intro u x
    apply Pasting.HEquiv.cancel_left (point_iso (iso A) x)
    exact (congrArg Pasting.HEquiv (t x)).mp ((u x).comp (point_iso (display (allMarks X)) x))
  intro u x
  apply Pasting.HEquiv.cancel_right (point_iso (display (allMarks X)) x)
  exact (congrArg Pasting.HEquiv (t x)).mpr ((point_iso (iso A) x).comp (u x))

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
