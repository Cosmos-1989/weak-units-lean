module
public import WeakUnits.WithinBlock

@[expose] public section

/-! # The value of an internal interval on a fibre with prescribed strings -/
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

open Blocks.Shear (double)
variable {p q l : Nat}

open Blocks (jointAt within length collapse block joint_succ separated)
open Repetition (kept_column lost_iff drop_column)
variable (S : Shape C) (x : Vtx S.len → Nat)

open Pasting.Arc (fibre)

variable (j : Fin S.len) (u : Vtx (x j.castSucc)) (v : Vtx (x j.succ))
open Pasting.Families (Replaces replace_via unchanged)

variable {S x} (b : Tag S A x) (i : Vtx S.len) (r : C.Obj) (f : ord.Hom (1 : Nat) (x i))

theorem fixed_value (t : (fibreAt S A x b).toSimp.obj n) :
    (act P (strand S x i r f) (strand_inc S x i r f)).app t.val.val =
      ((Room P r (points b i) (points b i)).constant ((move r _).app (inside c i f b)) n).val := by
  let g := act P (Strings.up (C.last r)) (Increasing.ident _)
  let l := hres P f
  have e := congrArg (fun w : ((repeats A).obj (x i)).obj n => w.val) (congrFun t.property i)
  have w : (act P (insert S x i) (insert_inc S x i)).app t.val.val =
      (P.obj (horizontal C (x i))).constant (b i).val n := e
  have y := P.comp (Theta.lift (susp C.pt) f.val) (insert S x i)
    (bright f.property) (bright (insert_inc S x i)) t.val.val
  have d := P.comp (Strings.up (C.last r)) (mul (Theta.lift (susp C.pt) f.val) (insert S x i))
    (bright (Increasing.ident _)) (bright (f.property.comp (insert_inc S x i))) t.val.val
  exact d.symm.trans ((congrArg g.app y.symm).trans
    ((congrArg (l.thenMap g).app w).trans ((l.thenMap g).natural (Arrow.drop n) (b i).val)))

theorem fixed_side {m : Hom (rep r 2) (Blocks.cell S x)} (h : Increasing m.outer)
    {s : Side} (k : Increasing (Strings.leg r s).outer)
    (a : mul (Strings.leg r s) m = strand S x i r f)
    (t : (fibreAt S A x b).toSimp.obj n) :
    (act P (Strings.leg r s) k).app ((act P m h).app t.val.val) =
      ((Room P r (points b i) (points b i)).constant ((move r _).app (inside c i f b)) n).val :=
  (by_comp (P := P) (h := k) (l := h) (w := strand_inc _ _ _ _ _) a t.val.val).trans
    (fixed_value c b i r f t)

theorem outer_side {m : Hom (rep (S.slot j) 2) (Blocks.cell S x)} (h : Increasing m.outer)
    {s : Side} (k : Increasing (Strings.leg (S.slot j) s).outer)
    (a : mul (Strings.leg (S.slot j) s) m = bridge S x j u v)
    (t : (fibreAt S A x b).toSimp.obj n) :
    (act P (Strings.leg (S.slot j) s) k).app ((act P m h).app t.val.val) =
      ((across c j u v b).app t).val :=
  by_comp (P := P) (h := k) (l := h) (w := bridge_inc _ _ _ _ _) a t.val.val

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
