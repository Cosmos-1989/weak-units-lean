module
public import WeakUnits.PushoutTest

@[expose] public section

/-! # Tensoring a generating test with any simplicial set preserves its lifting property -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

open Pasting (Sub PartialMap TrivialFibration)
namespace Parameter
variable {U V : Sub L}

def around (K : Simp) (U : Sub L) : Sub (times K L) :=
  ⟨fun t => U.has t.2,fun u _ => U.stable u⟩

theorem wider (K : Simp) (h : Pasting.Below U V) :
    Pasting.Below (around K U) (around K V) := fun t => h t.2

def pack (q : Transform ((X.tensor K).tensor U.toSimp) T) :
    Transform (X.tensor (around K U).toSimp) T where
  val x := ⟨fun t => (q.val x).app ((t.1,t.2.val.1),⟨t.2.val.2,t.2.property⟩),
    fun u t => (q.val x).natural u ((t.1,t.2.val.1),⟨t.2.val.2,t.2.property⟩)⟩
  natural f t := q.natural f ((t.1,t.2.val.1),⟨t.2.val.2,t.2.property⟩)

def read (q : Transform (X.tensor (around K U).toSimp) T) :
    Transform ((X.tensor K).tensor U.toSimp) T where
  val x := ⟨fun t => (q.val x).app (t.1.1,⟨(t.1.2,t.2.val),t.2.property⟩),
    fun u t => (q.val x).natural u (t.1.1,⟨(t.1.2,t.2.val),t.2.property⟩)⟩
  natural f t := q.natural f (t.1.1,⟨(t.1.2,t.2.val),t.2.property⟩)

def flat (q : PartialMap U ((X.tensor K).maps T)) :=
  Tensor.curry (pack (Tensor.uncurry q))

def unflat (q : PartialMap (around K U) (X.maps T)) :=
  Tensor.curry (read (Tensor.uncurry q))

theorem back (q : PartialMap U ((X.tensor K).maps T)) : unflat (flat q) = q := by
  unfold unflat flat
  rw [Tensor.uncurry_curry]
  exact Tensor.curry_uncurry q

theorem tensor {f : Transform X Y} (l : TrivialFibration (f.into T)) (K : Simp) :
    TrivialFibration ((f.tensor K).into T) := by
  intro L U V i s t e
  obtain ⟨q,a,b⟩ := l (wider K i) (flat s) (flat t) (congrArg flat e)
  exact ⟨unflat q,(congrArg unflat a).trans (back s),(congrArg unflat b).trans (back t)⟩

end Parameter
end
end SmallObject
end WeakUnits.Theta
