module
public import WeakUnits.IntervalSpine

@[expose] public section

/-! # Changing between local and ambient coordinates of the Segal product -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

def place (a : (Intervals F S).Obj) :
    Map (A.spans (blockAt a)).space (bars A a).space where
  app t :=
    ⟨⟨t.key.key,fun i => t.key.item (loc i.property),fun i => t.key.fits _⟩,
      fun j => t.item (col j.property),fun j => (t.fits _).trans (by
        apply Boundary.Pair.ext
        · exact congrArg t.key.item (start_loc j.property).symm
        exact congrArg t.key.item (end_loc j.property).symm)⟩
  natural _ _ := rfl

def number (a : (Intervals F S).Obj) :
    Map (bars A a).space (A.spans (blockAt a)).space where
  app t :=
    ⟨⟨t.key.key,fun i => t.key.item (vpos a i),fun i => t.key.fits _⟩,
      fun j => t.item (epos a j),fun j => (t.fits _).trans (by
        apply Boundary.Pair.ext
        · exact congrArg t.key.item (start_pos j)
        exact congrArg t.key.item (end_pos j))⟩
  natural _ _ := rfl

def coordinates (a : (Intervals F S).Obj) :
    Pasting.SimpIso (A.spans (blockAt a)).space (bars A a).space where
  to := place A a
  inv := number A a
  left t := Record.ext
    (Record.ext rfl fun i => congrArg t.key.item (local_vertex i))
    fun j => congrArg (show Fin a.val.src.1 → (P.obj (susp (F.obj a.val.src.2))).obj _ from t.item)
      (local_col j)
  right t := Record.ext
    (Record.ext rfl fun i => congrArg t.key.item (global_vertex i))
    fun j => congrArg t.item (global_col j)

def readBars (a : (Intervals F S).Obj) : Map (P.obj (blockAt a)) (bars A a).space :=
  (A.spine (blockAt a)).map.thenMap (coordinates A a).to

theorem read_trivial (h : A.Spinal (blockAt a)) :
    Pasting.TrivialFibration (readBars A a) :=
  Pasting.TrivialFibration.seq h (coordinates A a).trivial

end
end Rect
end Positive
end WeakUnits.Theta
