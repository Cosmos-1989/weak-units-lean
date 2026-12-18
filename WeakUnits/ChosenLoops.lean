module
public import WeakUnits.DiscretePins

@[expose] public section

/-! # Saturating a collection of loops over a discrete object space -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Pasting.Translation (Test hold)
variable {r : C.Obj}

namespace Units
variable (U : ∀ a : Obj P, (Room P C.pt a a).obj 0) (δ : Separated P)

abbrev E (P : Space (outer C)) := P.obj (susp C.pt)
abbrev edge (a : Obj P) : (E P).obj 0 := (U a).val

def marks : Marks (disk C) P where
  sub _ :=
    { has := fun t => ∃ a, (E P).quotient.app t = (E P).cls (edge U a)
      stable := by
        rintro n m f t ⟨a,w⟩
        exact ⟨a,((E P).quotient.natural f t).trans w⟩ }
  closed _ := by
    rintro _ _ _ _ e ⟨a,w⟩
    exact ⟨a,e.symm.trans w⟩

theorem is_marked (a : Obj P) : On (marks U) (U a) :=
  ⟨a,(E P).quotient_zero _⟩

theorem has : Has (marks U) := fun a => ⟨_,is_marked U a,room_first (U a)⟩

theorem at_class (u : (E P).obj 0) :
    ((marks U).sub ()).has u ↔ ∃ a, (E P).cls u = (E P).cls (edge U a) :=
  ⟨fun ⟨a,e⟩ => ⟨a,((E P).quotient_zero _).symm.trans e⟩,
    fun ⟨a,e⟩ => ⟨a,((E P).quotient_zero _).trans e⟩⟩

include δ
theorem loops : Loops (marks U) := by
  rintro m v ⟨a,g⟩
  have e := ((E P).quotient_zero (edge U a)).trans g.symm
  exact (separate δ (face P (Strings.source C.pt)) e a (at_node (U a) 0)).trans
    (separate δ (face P (target C.pt)) e a (at_node (U a) 1)).symm

theorem unique : endpoints (marks U) := by
  intro u v l r e
  obtain ⟨a,f⟩ := (at_class U u).mp l
  obtain ⟨b,g⟩ := (at_class U v).mp r
  have q : a = b := (room_first (U a)).symm.trans ((discrete_obj δ _ _
    (((congrArg (face P (Strings.source C.pt)).components f).symm.trans e).trans
      (congrArg (face P (Strings.source C.pt)).components g))).trans (room_first (U b)))
  subst b
  exact f.trans g.symm

theorem diagonal {u : (Room P C.pt a b).obj 0}
    (l : ((marks U).sub ()).has u.val) : a = b := by
  obtain ⟨c,e⟩ := (at_class U u.val).mp l
  exact (same_room δ u (U c) e).1.trans (same_room δ u (U c) e).2.symm

theorem on_iff (u : (Room P C.pt a a).obj 0) :
    On (marks U) u ↔ (Room P C.pt a a).cls u = (Room P C.pt a a).cls (U a) := by
  constructor
  · rintro h
    obtain ⟨b,w⟩ := (at_class U u.val).mp h
    obtain rfl := (same_room δ u (U b) w).1
    exact Closed.one (fixed_closed δ (S := susp C.pt) (pair a a)) (x := u) (y := U a) w
  intro h
  exact (at_class U _).mpr ⟨a,congrArg (atNodes P (susp C.pt) (pair a a)).incl.components h⟩

end Units

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
