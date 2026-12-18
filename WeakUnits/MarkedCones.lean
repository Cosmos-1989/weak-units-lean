module
public import WeakUnits.MarkedSlice

@[expose] public section

/-! # Marked coherent cones tested on the collapsed arrows -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

variable {a b : Entry W x}

abbrev fullRan (W : Wide C) (T : Pre C) := Ran.extend (embed W) (restrict W T)

def allowed (W : Wide C) (B : Collapses C) (T : Pre C) (x : C.Obj) :
    Sub ((fullRan W T).obj x) where
  has b := ∀ (i : B.kind) (t : C.hom (B.lower i) x),
    (T.act (B.arrow i)).saturation.has (((values W T x).eval (cell W B i t)).app b)
  stable := by
    intro m n u b h i t
    exact (congrArg (T.act (B.arrow i)).saturation.has
      (((values W T x).eval (cell W B i t)).natural u b)).mpr
        ((T.act (B.arrow i)).saturation.stable u (h i t))

theorem per_entry {b : ((fullRan W T).obj x).obj n} (h : (allowed W B T x).has b)
    (a : Entry W x) : (piece B T a).has (((values W T x).eval a).app b) := by
  intro i t f
  obtain ⟨c,l⟩ := h i t
  exact ⟨c,l.trans (((values W T x).transfer f).same b)⟩

theorem all_entries {b : ((fullRan W T).obj x).obj n} (h : (allowed W B T x).has b)
    (p : Bar.String (over W x) m) (u : Arrow m n) : (piece B T p.first).has (b.val p u) :=
  closed B T _ (Bar.Diagram.entry_component (P := values W T x) b p u).symm (per_entry h p.first)

theorem from_entries {b : ((fullRan W T).obj x).obj n}
    (h : ∀ a : Entry W x, (piece B T a).has (((values W T x).eval a).app b)) :
    (allowed W B T x).has b := by
  intro i t
  have e := h (cell W B i t) i t (Slice.unit _)
  exact (congrArg (T.act (B.arrow i)).saturation.has (T.ident _)).mp e

theorem allowed_closed (W : Wide C) (B : Collapses C) (T : Pre C) (x : C.Obj) :
    Pasting.ComponentsOf.Closed (allowed W B T x) := by
  intro m n b c e h
  apply from_entries
  intro a
  let p := (values W T x).eval a
  exact closed B T a ((p.quotient_natural b).trans ((congrArg p.components e).trans
    (p.quotient_natural _).symm)) (per_entry h a)

theorem eval_res (T : Pre C) (a : Entry W x) (f : C.hom x y)
    (b : ((fullRan W T).obj y).obj n) :
    ((values W T x).eval a).app (((fullRan W T).act f trivial).app b) =
      ((values W T y).eval (a.push f trivial)).app b :=
  eq_of_heq (Ran.congr b (Arrow.ident n) (Bar.String.post_const _ _ _))

def markedSystem (W : Wide C) (B : Collapses C) (T : Pre C) : ComponentSystem (fullRan W T) where
  part := allowed W B T
  closed := allowed_closed W B T
  act := by
    intro x y f _ n b h i t
    rw [eval_res]
    let g : (cell W B i (C.mul t f)).To ((cell W B i t).push f trivial) :=
      ⟨_,W.unit _,(C.left _).trans (C.assoc _ _ _)⟩
    exact (congrArg (T.act (B.arrow i)).saturation.has (T.ident _)).mp
      (per_entry h _ i (C.mul t f) g)

end
end Unital

end Positive
end WeakUnits.Theta
