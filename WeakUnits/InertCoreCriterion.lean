module
public import WeakUnits.InertConeCriterion

@[expose] public section

/-! # Core equivalence and the right Kan unit of the globe diagram on the full site -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {x : C.Obj} {n : Nat}

open Augmented
namespace Faces
variable (R : Faces W) (X : Pre C) (x : C.Obj)

theorem outer_square : outerMap R.origin x X =
    (Assignment.read R (Positive.restrict W X) x).thenMap
      (R.probesIso (Positive.restrict W X) x).to := by
  apply Map.ext
  intro m t
  apply Mor.ext
  intro g d q
  exact (X.act q.1.val).natural q.2 t

theorem outer_iff (k : InjectiveFibrant X) :
    TrivialFibration (restrictMap X (top (R.system.core x))) ↔
      HEquiv ((R.cone (Positive.restrict W X)).val x) := by
  have a := HEquiv.of_iso (represent x X)
  have b := HEquiv.of_iso (ordinaryCore R.origin x X)
  have c := HEquiv.of_iso (R.probesIso (Positive.restrict W X) x)
  have d := Faces.iff_cone (R := R) (P := Positive.restrict W X) (x := x)
    (outer_fibrant R.origin k)
  constructor
  · intro h
    have v : HEquiv (outerMap R.origin x X) := (a.comp (HEquiv.of_trivial h)).comp b
    rw [outer_square] at v
    exact d.mp (HEquiv.cancel_right c v)
  intro h
  have v := (d.mpr h).comp c
  rw [← outer_square] at v
  have w : HEquiv (restrictMap X (top (R.system.core x))) :=
    HEquiv.cancel_left a (HEquiv.cancel_right b v)
  intro L U V i
  exact KanFibration.of_equivalence
    (fun j h => (Mapping.lifts _ _ j).mpr (Cross.lift k _ j h)) w i

theorem full_iff (k : InjectiveFibrant X) :
    SegalFibrant R.system X ↔ Mor.Weak (R.cone (Positive.restrict W X)) :=
  ⟨fun g x => (R.outer_iff X x k).mp (g.core x),
    fun u => ⟨k,fun x => (R.outer_iff X x k).mpr (u x)⟩⟩

end Faces

end Globes
end
end WeakUnits.Theta.Positive
