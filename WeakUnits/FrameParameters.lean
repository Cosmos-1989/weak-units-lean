module
public import WeakUnits.ConditionalLifting
public import WeakUnits.SegalReflector

@[expose] public section

/-! # Two independent simplicial parameters in a lifting problem -/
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
open Pasting (PartialMap Sub val_eq)
variable {A B : Sub K} {U V : Sub L}

def rect (A : Sub K) (U : Sub L) : Sub (times K L) :=
  ⟨fun t => A.has t.1 ∧ U.has t.2,fun u _ h => ⟨A.stable u h.1,U.stable u h.2⟩⟩

theorem west (u : Pasting.Below A B) (U : Sub L) : Pasting.Below (rect A U) (rect B U) :=
  fun t h => ⟨u t.1 h.1,h.2⟩

theorem south (A : Sub K) (i : Pasting.Below U V) : Pasting.Below (rect A U) (rect A V) :=
  fun t h => ⟨h.1,i t.2 h.2⟩

def pair (q : Transform ((X.tensor A.toSimp).tensor U.toSimp) T) :
    Transform (X.tensor (rect A U).toSimp) T where
  val x := ⟨fun t => (q.val x).app ((t.1,⟨t.2.val.1,t.2.property.1⟩),⟨t.2.val.2,t.2.property.2⟩),
    fun u t => (q.val x).natural u ((t.1,⟨t.2.val.1,t.2.property.1⟩),⟨t.2.val.2,t.2.property.2⟩)⟩
  natural f t := q.natural f ((t.1,⟨t.2.val.1,t.2.property.1⟩),⟨t.2.val.2,t.2.property.2⟩)

def unpair (q : Transform (X.tensor (rect A U).toSimp) T) :
    Transform ((X.tensor A.toSimp).tensor U.toSimp) T where
  val x := ⟨fun t => (q.val x).app (t.1.1,⟨(t.1.2.val,t.2.val),t.1.2.property,t.2.property⟩),
    fun u t => (q.val x).natural u (t.1.1,⟨(t.1.2.val,t.2.val),t.1.2.property,t.2.property⟩)⟩
  natural f t := q.natural f (t.1.1,⟨(t.1.2.val,t.2.val),t.1.2.property,t.2.property⟩)

def total (q : PartialMap U ((X.tensor A.toSimp).maps T)) :=
  Tensor.curry (pair (Tensor.uncurry q))

def split (q : PartialMap (rect A U) (X.maps T)) :=
  Tensor.curry (unpair (Tensor.uncurry q))

theorem split_total (q : PartialMap U ((X.tensor A.toSimp).maps T)) : split (total q) = q := by
  unfold split total
  rw [Tensor.uncurry_curry]
  exact Tensor.curry_uncurry q

theorem total_split (q : PartialMap (rect A U) (X.maps T)) : total (split q) = q := by
  unfold split total
  rw [Tensor.uncurry_curry]
  exact Tensor.curry_uncurry q

theorem total_inj {q t : PartialMap U ((X.tensor A.toSimp).maps T)} (e : total q = total t) :
    q = t := (split_total q).symm.trans ((congrArg split e).trans (split_total t))

theorem total_restr (q : PartialMap V ((X.tensor B.toSimp).maps T)) (i : Pasting.Below U V) :
    total (q.restr i) = (total q).restr (south B i) := rfl

theorem total_tensor (q : PartialMap V ((Y.tensor B.toSimp).maps T)) (a : Transform X Y) :
    total (q.post ((a.tensor B.toSimp).into T)) = (total q).post (a.into T) := rfl

theorem total_vary (q : PartialMap V ((Y.tensor B.toSimp).maps T)) (u : Pasting.Below A B) :
    total (q.post ((Y.vary u.embed).into T)) = (total q).restr (west u V) := rfl

end Frame

end
end Entire
end Positive
end WeakUnits.Theta
