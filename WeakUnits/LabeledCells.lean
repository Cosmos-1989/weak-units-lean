module
public import WeakUnits.InteriorLifts

@[expose] public section

/-! # Each separated attaching shape occurs once over a specified labelled principal -/
namespace WeakUnits.Theta
open Site
namespace Erasure

open Collapse
variable {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {a b : (theta n).Obj} {r : K.obj (topGlobe n).obj}


noncomputable section
open Expansion (Cartesian OnTotal)
open Cellular (Shapes Layers)
variable {A : Part K} {B : Part L}

namespace Over
variable {W : Weights B} (u : Over A W) {q : Key B}

variable (z : Key A) (e : u.code z = q)

theorem projects (s : ((shapes W).obj q).obj a) :
    u.map.app ((u.cell z e).app s) = ((Unfold.forget (old W q)).app s).val := by
  have g : (u.cell z e).seq u.map =
      (Unfold.forget (old W q)).seq (W.principal.grading.forget q.val) := by
    apply Unfold.Assignment.from_interior
    intro x s h
    change u.map.app ((u.assign z e).map.app _) = ((Unfold.forget (old W q)).app _).val
    rw [Unfold.Assignment.at_inside,Unfold.project]
    exact (u.operation s h z e).choose_spec.1.2
  exact congrArg (fun f => NatMap.app f s) g

theorem interior_total (s : ((shapes W).obj q).obj a) (h : ¬ ((shapes W).rim q).has s) :
    total (X := K) ((u.cell z e).app s) = z.val := by
  let t := (Unfold.forget (old W q)).app s
  have p : ¬ (old W q).has t := h
  have r : (u.cell z e).app s = (u.operation t p z e).choose :=
    (congrArg (u.cell z e).app (Unfold.recover s h).symm).trans ((u.assign z e).at_inside t p)
  exact (congrArg (total (X := K)) r).trans (u.operation t p z e).choose_spec.1.1

theorem covered (s : K.obj a) (h : ¬ A.has s) :
    ∃ z : Key A, ∃ t : ((shapes W).obj (u.code z)).obj a,
      ¬ ((shapes W).rim _).has t ∧ (u.cell z rfl).app t = s := by
  let z : Key A := ⟨total (X := K) s,fun l => h ((u.domain s).mp (W.detect _ (by
    unfold total; rw [← u.map.natural]; exact (u.domain _).mpr l)))⟩
  have g : W.principal.over (u.code z).val (u.map.app s) :=
    ⟨fun k => h ((u.domain _).mp k),(u.map.natural _ _).symm⟩
  let w := W.principal.lift _ g
  have m : ¬ (old W (u.code z)).has w := (W.principal.fresh _).mpr g
  refine ⟨z,Unfold.interior w m,Unfold.fresh w m,?_⟩
  exact ((u.assign z rfl).at_inside w m).trans ((u.operation w m z rfl).choose_spec.2 s ⟨rfl,rfl⟩).symm
end Over
end
end Erasure
end WeakUnits.Theta
