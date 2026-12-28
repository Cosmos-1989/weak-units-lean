module
public import Geometry.StrictCylinderFunctor

@[expose] public section

/-! # The labelled positive nerve of the completed pushout -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site


open Theta.Positive
namespace MarkedCompletion
open Cylinders
open Disks (globes)
variable {n : ℕ} {P Q R : Positive.Space (site n)}
    (A : Marking (globes n) P) {D : Marking (globes n) Q} {E : Marking (globes n) R}

def label : Mor P (restrict (site n) (read (completed A))) :=
  (Realization.insert A).seq (Positive.arrow (site n) (readMap (iso A).inv))

theorem labelled : (A.valid (read (completed A))).has (label A).plain :=
  ((A.post (readMap (iso A).inv)).app ⟨_,Realization.marked A⟩).property

theorem identify_label :
    (label A).seq (Positive.arrow (site n) (readMap (iso A).hom)) = Realization.insert A := by
  have e : (readMap (iso A).inv).thenMap (readMap (iso A).hom) = Transform.id _ :=
    congrArg readMap (iso A).inv_hom_id
  exact congrArg (fun p => (Realization.insert A).seq (Positive.arrow (site n) p)) e

theorem unit_label :
    ((Forms.thetaForms n).eta P).seq (Positive.arrow (site n) (readMap (unit A))) = label A := by
  have e := together A
  have r : unit A = (transform (marks A).inclusion ≫
      transform (Realization.Completion.unit (Realization.object A))) ≫ (iso A).inv :=
    (Iso.eq_comp_inv _).mpr e
  rw [r]
  rfl

theorem iso_restriction (T : Pre (theta n)) :
    Pasting.TrivialFibration ((readMap (iso A).inv).into T) :=
  (SmallObject.Pushout.identify_maps
    (q := readMap (iso A).inv) (p := readMap (iso A).hom)
    (congrArg readMap (iso A).inv_hom_id) (congrArg readMap (iso A).hom_inv_id) T).trivial

theorem lifting (T : Pre (theta n)) (k : Outer.CompleteSegal T) :
    Pasting.TrivialFibration (Realization.test A (label A) (labelled A) T) :=
  Pasting.TrivialFibration.seq (iso_restriction A T) (Realization.lifting A k)

theorem presents : Realization.Presents A (label A) (labelled A) :=
  fun _ k => Pasting.HEquiv.of_trivial (lifting A _ k)

theorem natural_label {A : Marking (globes n) P} (h : Marking.Hom A D) :
    (label A).seq (Positive.arrow (site n) (readMap (send h))) = h.map.seq (label D) := by
  have e : (iso A).inv ≫ send h = transform (Realization.send h) ≫ (iso D).inv := by
    rw [Iso.eq_comp_inv,Category.assoc,natural,Iso.inv_hom_id_assoc]
  have e' := congrArg readMap e
  rw [read_comp,read_comp] at e'
  exact (congrArg (fun t => (Realization.insert A).seq (Positive.arrow (site n) t)) e').trans
    (congrArg (fun q => q.seq (Positive.arrow (site n) (readMap (iso D).inv)))
      (Realization.natural h))

end MarkedCompletion
end
end WeakUnits.Geometry.Sites
