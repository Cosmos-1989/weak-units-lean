module
public import WeakUnits.RectangularAdjustment
public import WeakUnits.LabelledRows
public import WeakUnits.OuterDensity

@[expose] public section

/-! # Passage from fully natural inner variables to positive inner variables -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

open Row (boxes)

variable {P : Space W.step}

def narrow (W : Wide C) : Index W.step (Unital.outer C) where
  obj S := S
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := ⟨h.1,fun _ _ _ => trivial⟩

def mix (W : Wide C) : Index (inj W) (lattice C) where
  obj S := S
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := ⟨h.1,trivial⟩

def withOrdinal (F : Index V W) : Index (inj V) (inj W) where
  obj x := (x.1,F.obj x.2)
  map f := (f.1,F.map f.2)
  ident _ := Prod.ext rfl (F.ident _)
  comp _ _ := Prod.ext rfl (F.comp _ _)
  keep h := ⟨h.1,F.keep h.2⟩

abbrev smaller (W : Wide C) (R : Space (lattice C)) := (rectified R).pull (narrow W)
abbrev ArrowData (P : Space W.step) (R : Space (lattice C)) :=
  Mor (P.pull (boxes W)) (R.pull (mix W))

def takePoint (P : Space W.step) (S : Shape C) (i : Fin (S.len+1)) :=
  P.act (Strings.vertex S i.val (Nat.le_of_lt_succ i.isLt)) (vertex_mem W _ _)

variable (a : ArrowData P R) (o : Map (P.obj (pt C)) (discrete I))

def Aligned : Prop := ∀ {m} (t : C.Obj) (z : (P.obj (block 0 t)).obj m),
  (B.iso t).to.app ((a.val (0,t)).app z) = o.app ((takePoint P (block 0 t) (0 : Fin 1)).app z)

theorem at_end (l : Aligned B a o) (t : C.Obj) (i : Fin 2) (z : (P.obj (susp t)).obj n) :
    (atEnd B t i).app ((a.val (1,t)).app z) = o.app ((takePoint P (susp t) i).app z) := by
  let f : (delta C).hom (0,t) (1,t) := (Arrow.pick i,C.unit t)
  have h : (inj W).has f := ⟨Increasing.of_hits fun i => Fin.elim0 i,W.unit _⟩
  refine (congrArg (B.iso t).to.app (a.natural f h z).symm).trans ((l t _).trans ?_)
  refine congrArg o.app ((P.comp _ _ _ _ _).trans ?_)
  have e : mul (Strings.vertex (block 0 t) 0 (Nat.zero_le _)) ((boxes W).map f) =
      Strings.vertex (susp t) i.val (Nat.le_of_lt_succ i.isLt) := point_one rfl
  have u {g g' : Hom (pt C) (susp t)} (p : W.step.has g) (q : W.step.has g') (v : g = g') :
      (P.act g p).app z = (P.act g' q).app z := by cases v; rfl
  exact u _ _ e

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
