module
public import WeakUnits.EnrichedMapping

@[expose] public section

/-! # Gluing partial simplicial maps on two subobjects, including degeneracies -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

def Sub.union (U V : Sub K) : Sub K where
  has s := U.has s ∨ V.has s
  stable u _ h := h.imp (U.stable u) (V.stable u)

theorem Sub.first (U V : Sub K) : Below U (U.union V) := fun _ => Or.inl
theorem Sub.second (U V : Sub K) : Below V (U.union V) := fun _ => Or.inr

namespace PartialMap

def EqualOn (a : PartialMap U X) (b : PartialMap V X) : Prop :=
  ∀ {n} (x : K.obj n) (h : U.has x) (k : V.has x), a.val x h = b.val x k

variable (a : PartialMap U X) (b : PartialMap V X)

noncomputable def atUnion (x : K.obj n) (h : (U.union V).has x) : X.obj n := by
  classical
  exact if l : U.has x then a.val x l else b.val x (h.resolve_left l)

theorem on_first (x : K.obj n) (h : U.has x) :
    atUnion a b x (.inl h) = a.val x h := by
  unfold atUnion
  exact dite_eq_left h

theorem on_second (e : a.EqualOn b) (x : K.obj n) (h : V.has x) :
    atUnion a b x (.inr h) = b.val x h := by
  by_cases u : U.has x
  · exact (on_first a b x u).trans (e x u h)
  unfold atUnion
  exact dite_eq_right u

noncomputable def glue (e : a.EqualOn b) : PartialMap (U.union V) X where
  val := atUnion a b
  natural := by
    intro m n u x h
    rcases h with l|l
    · exact (on_first a b _ (U.stable u l)).trans
        ((a.natural u x l).trans (congrArg (X.act u) (on_first a b x l).symm))
    exact (on_second a b e _ (V.stable u l)).trans
      ((b.natural u x l).trans (congrArg (X.act u) (on_second a b e x l).symm))

theorem first (e : a.EqualOn b) (x : K.obj n) (h : U.has x) :
    (a.glue b e).val x (.inl h) = a.val x h := on_first a b x h

theorem second (e : a.EqualOn b) (x : K.obj n) (h : V.has x) :
    (a.glue b e).val x (.inr h) = b.val x h := on_second a b e x h

end PartialMap
end WeakUnits.Pasting
