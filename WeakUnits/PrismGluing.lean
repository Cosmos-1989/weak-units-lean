module
public import WeakUnits.PrismLabels

@[expose] public section

/-! # Gluing a marked label on one more piece of the prism -/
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

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

namespace Tile
variable (P : Tile S j) {f : Hom A S} {t : Arrow A.len 1}

abbrev domain (P : Tile S j) (T : Pre (wreath C)) := (sub T (entry P.proj)).toSimp

def edge (P : Tile S j) (T : Pre (wreath C)) :=
  (sub T (entry P.proj)).incl.thenMap (T.act P.face)

def diag (T : Pre (wreath C)) (S : Shape C) (j) : Map (stage T S (j+1)) (T.obj S) where
  app x := x.val (Theta.unit S) _ (diagonal_above _ _)
  natural _ _ := rfl

def part (P : Tile S j) (T : Pre (wreath C)) : Map (stage T S j) (P.domain T) where
  app x := ⟨x.val P.proj P.tick P.above,by
    rintro ⟨⟩ u g
    let r : Hom (susp C.pt) P.obj := g.leg
    have e : mul r P.proj = mul ((wreath C).last (susp C.pt)) u := g.comm
    apply (congrArg (Outer.one T).saturation.has (x.natural _ _ P.above r)).mp
    apply x.marked
    exact (congrArg (fun y => y.outer.last) e).trans (congrArg (fun y => y.outer.first) e).symm⟩
  natural _ _ := rfl

theorem square (x : (stage T S j).obj n) :
    (P.edge T).app ((P.part T).app x) = (diag T S j).app ((skip T S j).app x) :=
  (x.natural _ _ P.above P.face).symm.trans (x.congr (b := (diagonal_above (Theta.unit S) j).lower) P.face_id P.face_time)

variable (x : Label T S (j+1) n) (v : (P.domain T).obj n)
  (e : (P.edge T).app v = (diag T S j).app x)

open Classical in
def assemble (a : Above j f t) : (T.obj A).obj n :=
  if d : Above (j+1) f t then x.val f t d else (T.act (P.decode a (cover d))).app v.val

theorem old (d : Above (j+1) f t) :
    P.assemble x v d.lower = x.val f t d := dite_eq_left d

include e in
theorem added (a : Above j f t) (l : Left j f t) :
    P.assemble x v a = (T.act (P.decode a l)).app v.val := by
  by_cases w : Above (j+1) f t
  · have z := x.natural _ _ (diagonal_above (Theta.unit S) j) f
    refine (P.old x v w).trans ((x.congr (a := w) (b := (diagonal_above (Theta.unit S) j).pre f)
      (Theta.right f).symm (diagonal w l).symm).trans (z.trans ?_))
    exact (congrArg (T.act f).app e.symm).trans ((T.comp f P.face v.val).trans
      (congrArg (fun r => (T.act r).app v.val) (P.meet w l).symm))
  exact dite_eq_right w

def glue (_e : (P.edge T).app v = (diag T S j).app x) : Label T S j n where
  val _ _ a := P.assemble x v a
  natural f t a g := by
    by_cases d : Above (j+1) f t
    · exact (P.old x v (d.pre g)).trans ((x.natural f t d g).trans
        (congrArg (T.act g).app (P.old x v d).symm))
    exact (P.added x v _e _ ((cover d).pre g)).trans
      ((congrArg (fun r => (T.act r).app v.val) (P.natural a (cover d) g)).trans
        ((T.comp _ _ _).symm.trans (congrArg (T.act g).app (P.added x v _e a (cover d)).symm)))
  marked f t a b := by
    by_cases d : Above (j+1) f t
    · exact (congrArg (Outer.one T).saturation.has (P.old x v d)).mpr (x.marked f t d b)
    rw [P.added x v _e a (cover d)]
    apply P.marked _ v.val v.property
    rw [P.first]
    exact b

end Tile

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
