module
public import WeakUnits.LoopFibrations

@[expose] public section

/-! # Marked edges and vertices in the fibre of one repetition -/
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

theorem one_identity {u : Arrow 1 1} (h : Increasing u) : u = Arrow.ident _ := by
  have a := h 0 1 (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_lt_succ _)
  have b := u.bound 1 (Nat.le_refl _)
  apply Arrow.ext
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact show u.atV 0 _ = 0 by omega
  exact show u.atV 1 _ = 1 by omega

theorem one_iff (A : Marks (disk C) P) (t : (P.obj (susp C.pt)).obj n) :
    (allMarked A 1).has t ↔ (A.sub ()).has t := by
  have e {u : Arrow 1 1} (h : Increasing u) :
      (act P (Theta.lift (susp C.pt) u) h).app t = t :=
    (by_arrow (g := Theta.unit (susp C.pt)) (h := h) (l := Increasing.ident _)
      (horizontal_ext (one_identity h)) t).trans (P.ident _)
  exact ⟨fun p => (congrArg (A.sub ()).has (e (Increasing.ident _))).mp
    (p _ (Increasing.ident _)),fun d _ h => (congrArg (A.sub ()).has (e h)).mpr d⟩

def Has (A : Marks (disk C) P) :=
  ∀ z : (P.obj (pt C)).obj 0, ∃ u : (P.obj (susp C.pt)).obj 0, (A.sub ()).has u ∧
    (face P (Strings.source C.pt)).app u = z

theorem singleton (h : Has A) (z : (P.obj (pt C)).obj 0) :
    Nonempty (((fixed c z).obj (1 : Nat)).obj 0) := by
  obtain ⟨u,e,w⟩ := h z
  exact ⟨⟨⟨u,(one_iff A u).mpr e⟩,w.trans ((P.obj (pt C)).constant_zero _).symm⟩⟩

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
