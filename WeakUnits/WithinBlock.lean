module
public import WeakUnits.CrossProjection

@[expose] public section

/-! # An arbitrary interval inside one block represents a marked loop -/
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

variable (i : Vtx S.len) (r : C.Obj) (f : ord.Hom (1 : Nat) (x i))

def strand := mul (Strings.up (C.last r))
  (mul (Theta.lift (susp C.pt) f.val) (insert S x i))

theorem strand_inc : Increasing (strand S x i r f).outer :=
  (Increasing.ident _).comp (f.property.comp (insert_inc S x i))

theorem strand_test (p : Hom (susp r) (Blocks.cell S x))
    (l : p.outer.first = (pos x i (atVertex f.val 0)).val)
    (h : p.outer.last = (pos x i (atVertex f.val 1)).val) :
    p = strand S x i r f := by
  have w : p.outer = (strand S x i r f).outer := by
    change p.outer = (Arrow.ident 1).comp (f.val.comp (insert S x i).outer)
    erw [insert_outer]
    exact arrow_ext l h
  apply (padded S x).cancel w
  have same : (mul p (project S x)).outer = (mul (strand S x i r f) (project S x)).outer :=
    congrArg (fun a => Arrow.comp a (project S x).outer) w
  have d : (mul (strand S x i r f) (project S x)).outer.last =
      (mul (strand S x i r f) (project S x)).outer.first := by
    unfold strand
    erw [Theta.assoc,Theta.assoc,insert_proj,comp_constant]
    rfl
  have e : (mul p (project S x)).outer.last = (mul p (project S x)).outer.first := by
    erw [same]
    exact d
  rw [constant_iff _ e,constant_iff _ d]
  have y := congrArg Arrow.first same
  exact congrArg (mul ((wreath C).last (susp r))) (point_one y)

variable {S x} (b : Tag S A x)
def inside : (Room P C.pt (points b i) (points b i)).obj 0 :=
  ⟨(hres P f).app (b i).val,funext fun l =>
    (pointed _ f.property l (b i).val).trans
      (((independent c (b i) _).symm.trans ((P.obj (pt C)).constant_zero _).symm).trans
        (congrArg (fun w => (P.obj (pt C)).constant w 0)
          (pair_cases (q := fun u => points b i = pair (points b i) (points b i) u) rfl rfl l)))⟩

theorem marked_inside : On A (inside c i f b) := (b i).property _ f.property

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
