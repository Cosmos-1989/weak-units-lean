module
public import WeakUnits.Cotensor
public import WeakUnits.TreeLifting

@[expose] public section

/-! # The mapping-space lifting condition as a right lifting problem -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

open Pasting (PartialMap Sub)
open Cotensor

variable {U V : Sub K}

def curry (f : PartialMap U (X.maps T)) : Transform X (T.cotensor U.toSimp) :=
  transpose (Tensor.uncurry f)

def uncurry (f : Transform X (T.cotensor U.toSimp)) : PartialMap U (X.maps T) :=
  Tensor.curry (evaluate f)

theorem curry_uncurry (f : Transform X (T.cotensor U.toSimp)) :
    curry (uncurry f) = f := by
  unfold curry uncurry
  rw [Tensor.uncurry_curry,Cotensor.left]

theorem uncurry_curry (f : PartialMap U (X.maps T)) :
    uncurry (curry f) = f := by
  unfold uncurry curry
  rw [Cotensor.right,Tensor.curry_uncurry]

theorem curry_post (f : Transform X Y) (s : PartialMap U (Y.maps T)) :
    f.thenMap (curry s) = curry (s.post (f.into T)) :=
  Transform.ext fun x _ t => Pasting.Map.ext fun {m} a =>
    congrArg (fun z => ((Tensor.uncurry s).val x).app (m := m) (z,a.1))
      ((f.val x).natural a.2 t).symm

theorem lift_iff (f : Transform X Y) (T : Pre C) (h : Pasting.Below U V) :
    Pasting.Lifts (f.into T) h ↔ Lifts f (T.varyRight h.embed) := by
  constructor
  · intro k s t e
    obtain ⟨w,l,r⟩ := k (uncurry t) (uncurry s) (congrArg (uncurry (U := U)) e.symm)
    refine ⟨curry w,?_,?_⟩
    · exact (curry_post f w).trans ((congrArg curry r).trans (curry_uncurry s))
    exact (congrArg curry l).trans (curry_uncurry t)
  intro k s t e
  obtain ⟨w,l,r⟩ := k (curry t) (curry s) ((congrArg curry e.symm).trans (curry_post f s).symm)
  exact ⟨uncurry w,(congrArg (uncurry (U := U)) r).trans (uncurry_curry s),
    (congrArg (uncurry (U := V)) l).trans (uncurry_curry t)⟩

theorem free_trivial (J : I → Test C) (X T : Pre C)
    (k : ∀ i, Pasting.TrivialFibration ((J i).inc.into T)) :
    Pasting.TrivialFibration ((unit J X).into T) :=
  fun h => (lift_iff _ _ h).mpr (free_lifts _ _ (fun i => (lift_iff _ _ h).mp (k i h)))

end
end SmallObject
end WeakUnits.Theta
