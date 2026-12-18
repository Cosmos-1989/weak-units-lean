module
public import WeakUnits.FrameObject
public import WeakUnits.TensorTest
public import WeakUnits.BoundaryLifting

@[expose] public section

/-! # Mapping-space lifting from one generating square per simplicial degree -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Frame
variable (a : Transform X Y) (i : Map K L)

theorem enriched (m : Mono a) (k : ∀ n, Function.Injective (@i.app n))
    (t : InjectiveFibrant T) (h : TrivialFibration (a.into T)) :
    TrivialFibration ((incl a i).into T) := by
  have b := HEquiv.of_trivial ((pushout a i m k).enriched (SmallObject.Parameter.tensor h K))
  intro Z U V u
  exact (Pasting.KanFibration.trivial_iff (Entire.kan (mono a i) t)).mpr
    (HEquiv.cancel_right (f := (incl a i).into T) b (HEquiv.of_trivial (SmallObject.Parameter.tensor h L))) u

variable {U V : Pasting.Sub K}

theorem lifts (m : Mono a) (u : Pasting.Below U V) (h : Extends (incl a u.embed) T) :
    Pasting.Lifts (a.into T) u := by
  intro s t e
  obtain ⟨b,l,r⟩ := (pushout a u.embed m u.one).glue (Tensor.uncurry s)
    (Tensor.uncurry t) (congrArg Tensor.uncurry e)
  obtain ⟨q,w⟩ := h b
  refine ⟨Tensor.curry q,Tensor.uncurry_inj ?_,Tensor.uncurry_inj ?_⟩
  · rw [Tensor.uncurry_restr,Tensor.uncurry_curry]
    exact (congrArg (fun j => (edge a u.embed).thenMap j) w).trans l
  rw [Tensor.uncurry_post,Tensor.uncurry_curry]
  exact (congrArg (fun j => (side a u.embed).thenMap j) w).trans r

open Pasting.Skeleta (attachBoundary)
def generator (n : Nat) : Test C where
  src := object a (Pasting.Below.embed (attachBoundary n))
  dst := Y.tensor (Pasting.full (simplex n)).toSimp
  inc := incl a (Pasting.Below.embed (attachBoundary n))
  mono := mono _ _

theorem valid (m : Mono a) (t : InjectiveFibrant T) (h : TrivialFibration (a.into T)) (n) :
    TrivialFibration ((generator a n).inc.into T) :=
  enriched a _ m (Pasting.Below.one (attachBoundary n)) t h

theorem criterion (m : Mono a) (h : ∀ n, Extends (generator a n).inc T) :
    TrivialFibration (a.into T) :=
  Pasting.Skeleta.trivial_iff.mpr (fun n => lifts a m (attachBoundary n) (h n))

end Frame
end
end Entire
end Positive
end WeakUnits.Theta
