module
public import WeakUnits.BlockUnitalization
public import WeakUnits.AnchoredTriangles

@[expose] public section

/-! # Reading the common label of a string of marked loops -/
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

theorem fromPoint (v : Hom (pt C) S) : Increasing v.outer :=
  Increasing.of_hits fun i => Fin.elim0 i

def face (P : Space (outer C)) (v : Hom (pt C) S) := act P v (fromPoint v)

def node (P : Space (outer C)) (S : Shape C) (v : Vtx S.len) := face P (atPoint S v)

def Loops := ∀ {n} (v : (P.obj (susp C.pt)).obj n), (A.sub ()).has v →
  (face P (Strings.source C.pt)).app v = (face P (Strings.target C.pt)).app v

variable {A}
theorem pointed (f : Hom S D) (h : Increasing f.outer) (i : Vtx S.len)
    (t : (P.obj D).obj n) :
    (node P S i).app ((act P f h).app t) = (node P D (atVertex f.outer i)).app t :=
  by_comp (f := atPoint S i) (g := f) (h := fromPoint _) (l := h)
    (u := atPoint D (atVertex f.outer i)) (w := fromPoint _) (point_one rfl) t

theorem independent (c : Loops A) (t : ((repeats A).obj m).obj n) (v : Vtx m) :
    (node P (horizontal C m) 0).app t.val = (node P (horizontal C m) v).app t.val := by
  cases m with
  | zero =>
    have e : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt))
    subst v
    rfl
  | succ m =>
    refine Fin.cases rfl (fun i => ?_) v
    let f := Blocks.ray i
    let g := Theta.lift (susp C.pt) f.val
    exact (pointed g f.property 0 t.val).symm.trans
      ((c _ (t.property f.val f.property)).trans (pointed g f.property (1 : Vtx 1) t.val))

def labels (A : Marks (disk C) P) (c : Loops A) : (repeats A).Base (P.obj (pt C)) where
  proj m := (allMarked A m).incl.thenMap (node P (horizontal C m) 0)
  fixed f t := (pointed (Theta.lift (horizontal C _) f.val) f.property 0 t.val).trans
    (independent c t _).symm

theorem at_zero (c : Loops A) (t : ((repeats A).obj (0 : Nat)).obj n) :
    ((labels A c).proj (0 : Nat)).app t = t.val :=
  (by_arrow (P := P) (f := atPoint (pt C) 0) (h := fromPoint _)
    (g := Theta.unit _) (l := Increasing.ident _) vertex_pt t.val).trans (P.ident _)

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
