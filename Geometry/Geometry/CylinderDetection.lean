module
public import Geometry.CylinderComparisons

@[expose] public section

/-! # Detection of weak equivalences with the same completed cylinder functor -/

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

theorem point_iso {C : Theta.Cat} {X Y : Full C} (e : X ≅ Y) (x : C.Obj) :
    Pasting.HEquiv ((readMap e.hom).val x) := by
  let d : Pasting.SimpIso ((read X).obj x) ((read Y).obj x) :=
    { «to» := (readMap e.hom).val x
      inv := (readMap e.inv).val x
      left := fun {n} t =>
        congrArg (fun q : X ⟶ X => ((readMap q).val x).app (m := n) t) e.hom_inv_id
      right := fun {n} t =>
        congrArg (fun q : Y ⟶ Y => ((readMap q).val x).app (m := n) t) e.inv_hom_id }
  exact Pasting.HEquiv.of_iso d

theorem iso_pointwise : pointwise (theta n) (iso A).hom :=
  fun x => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv (point_iso (iso A) x.unop))

theorem fixed : Fibrant (completed A) := (complete A).1

theorem original_fixed : Fibrant (prescribed A) :=
  ((complete_iff (prescribed A)).mpr (Realization.complete A)).1

theorem truncated :
    Truncated (completed A) ↔ Rect.Multi.Top (Realization.realize A) := by
  have e := (Presented.topTheta n).invariant (iso A).hom (fixed A)
    (original_fixed A) (iso_pointwise A)
  have j : Complete (prescribed A) := (complete_iff _).mpr (Realization.complete A)
  exact ⟨fun t => (truncated_iff _).mp (e.mp ⟨complete A,t⟩).2,
    fun t => (e.mpr ⟨j,(truncated_iff _).mpr t⟩).2⟩

variable {A} (h : Marking.Hom A D)

theorem detects : pointwise (theta n) (send h) ↔ Realization.Pointwise (Realization.send h) := by
  rw [pointwise_fibrant _ (fixed A) (fixed D)]
  have e (x : (theta n).Obj) :=
    congrArg (fun f => (readMap f).val x) (natural h)
  constructor
  · intro w x
    apply Pasting.HEquiv.cancel_left (point_iso (iso A) x)
    rw [← show _ = ((readMap (iso A).hom).val x).thenMap ((Realization.send h).val x) from e x]
    exact (w x).comp (point_iso (iso D) x)
  intro w x
  apply Pasting.HEquiv.cancel_right (point_iso (iso D) x)
  rw [show ((readMap (send h)).val x).thenMap ((readMap (iso D).hom).val x) = _ from e x]
  exact (point_iso (iso A) x).comp (w x)

end MarkedCompletion
end
end WeakUnits.Geometry.Sites
