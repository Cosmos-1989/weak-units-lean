module
public import WeakUnits.InertEvaluation

@[expose] public section

/-! # Core restriction agrees with the limit cone on globes before taking components -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {x : C.Obj} {n : Nat}
open Augmented
namespace Faces
variable (R : Faces W) (U : Subsite W) (l : ∀ x, R.system.globe x → U.mem x)
    (r : Closed R.system U) (Y : Pre (allowed U)) (z : Augmented.Shape U)

theorem on_probe :
    innerMap r R.origin l z Y =
      (((evalIso U z (Augmented.forget Y)).to.thenMap
        (Assignment.read R (Subsite.extend (Augmented.forget Y)) z.val)).thenMap
        (R.probesIso (Subsite.extend (Augmented.forget Y)) z.val).to).thenMap
          (R.coreIso U l r Y z).to := by
  apply Map.ext
  intro m t
  apply Mor.ext
  intro a d q
  let g := atShape R.origin l a
  let f := project r R.origin l z a q.1.property
  let u := evalIso U z (Augmented.forget Y)
  have e := (Subsite.evaluate (Augmented.forget Y)).natural (x := g) (y := z)
    q.1.val (R.mem _ q.1.property) (u.to.app t)
  have v := e.trans (congrArg (Y.act f).app (u.left t))
  exact ((Y.act f).natural q.2 t).trans
    ((congrArg ((Y.obj (coord U g)).act q.2) v.symm).trans
      (((Subsite.evaluate (Augmented.forget Y)).val g).natural q.2 _).symm)

theorem read_iff :
    HEquiv (innerMap r R.origin l z Y) ↔
    HEquiv (Assignment.read R (Subsite.extend (Augmented.forget Y)) z.val) := by
  rw [on_probe]
  have a := HEquiv.of_iso (evalIso U z (Augmented.forget Y))
  have b := HEquiv.of_iso (R.probesIso (Subsite.extend (Augmented.forget Y)) z.val)
  have c := HEquiv.of_iso (R.coreIso U l r Y z)
  exact ⟨fun h => HEquiv.cancel_left a (HEquiv.cancel_right b (HEquiv.cancel_right c h)),
    fun k => ((a.comp k).comp b).comp c⟩

end Faces
end Globes
end
end WeakUnits.Theta.Positive
