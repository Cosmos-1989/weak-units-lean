module
public import WeakUnits.MarkedCones

@[expose] public section

/-! # The marked right extension as a homotopy limit of unions of components -/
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

abbrev right (W : Wide C) (B : Collapses C) (T : Pre C) := (markedSystem W B T).space

theorem fibrant (W : Wide C) (B : Collapses C) (k : ∀ x, KanObject (T.obj x)) :
    Fibrant (right W B T) :=
  (markedSystem W B T).fibrant (Ran.fibrant _ k)

def cones (W : Wide C) (B : Collapses C) (T : Pre C) (x : C.Obj) :
    Pasting.SimpIso ((right W B T).obj x) (parts W B T x).limit where
  to :=
    { app := fun s =>
        ⟨fun p u => ⟨_,all_entries s.property p u⟩,fun v p u => Subtype.ext (s.val.natural v p u)⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun b => ⟨(forget W B T x).onLimit.app b,from_entries (fun a =>
        (b.val (Bar.String.const (J := over W x) a _) (Arrow.ident _)).property)⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

def unit (W : Wide C) (B : Collapses C) (T : Pre C) : Mor (whole T) (right W B T) :=
  (markedSystem W B T).lift (Ran.unit (embed W) (whole T)) (by
    intro x n v
    exact from_entries (fun a => piece_unit (T := T) B a _))

def cone (W : Wide C) (B : Collapses C) (T : Pre C) (x : C.Obj) :
    Map (T.obj x) (parts W B T x).limit :=
  ((unit W B T).val x).thenMap (cones W B T x).to

theorem weak_iff (W : Wide C) (B : Collapses C) (T : Pre C) :
    (unit W B T).Weak ↔ ∀ x, HEquiv (cone W B T x) :=
  ⟨fun w x => (w x).comp (.of_iso (cones W B T x)),
    fun w x => HEquiv.cancel_right (.of_iso (cones W B T x)) (w x)⟩

end
end Unital

end Positive
end WeakUnits.Theta
