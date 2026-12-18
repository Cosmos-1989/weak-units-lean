module
public import WeakUnits.ExtraFunctor
public import WeakUnits.ConeRetraction
public import WeakUnits.WreathGate

@[expose] public section

/-! # The outer degeneracy marking on the representable slice -/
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

namespace Repetition

open Ordinal (size old fresh down)
variable {a b c : Term S}

variable {T X : Pre (wreath C)}

def disk (C : Cat) : Collapses (wreath C) :=
  ⟨Unit,fun _ => susp C.pt,fun _ => pt C,fun _ => (wreath C).last _⟩

abbrev sub (T : Pre (wreath C)) (a : Term S) := piece (disk C) T a

abbrev diagram (T : Pre (wreath C)) (S : Shape C) := parts (outer C) (disk C) T S

theorem through {p : Hom (shape a) D} {d : Hom D S} (l : Increasing d.outer)
    (e : mul p d = arrow a) (t : Hom (pt C) S) (f : (cell (outer C) (disk C) () t).To a) :
    (mul (leg f) p).outer.last = (mul (leg f) p).outer.first := by
  have w : mul (mul (leg f) p) d = mul ((wreath C).last (susp C.pt)) t :=
    (Theta.assoc _ _ _).trans ((congrArg (mul (leg f)) e).trans f.comm)
  exact l.mono (hi := (mul (leg f) p).outer.last_le)
    (hj := (mul (leg f) p).outer.bound 0 (Nat.zero_le _))
    ((congrArg (fun z => z.outer.last) w).trans (congrArg (fun z => z.outer.first) w).symm)

theorem lands {p : Hom (shape a) D} {d : Hom D S} (l : Increasing d.outer)
    (e : mul p d = arrow a) (x : (T.obj D).obj n) : (sub T a).has ((T.act p).app x) := by
  rintro ⟨⟩ t f
  have z := constant_iff _ (through l e t f)
  let v := vertex D (mul (leg f) p).outer.first ((mul (leg f) p).outer.bound _ _)
  have w : (T.act f.leg).app ((T.act p).app x) =
      (T.act ((wreath C).last (susp C.pt))).app ((T.act v).app x) :=
    (T.comp _ _ _).trans ((congrArg (fun u => (T.act u).app x) z).trans (T.comp _ _ _).symm)
  exact (congrArg (T.act ((wreath C).last (susp C.pt))).saturation.has w).mpr
    (Pasting.Map.sat _ _)

theorem entire (h : Increasing (arrow a).outer) (x : (T.obj a.src).obj n) :
    (sub T a).has x :=
  (congrArg (sub T a).has (T.ident x)).mp (lands h (Theta.left _) x)

def reduceMap (T : Pre (wreath C)) (S : Shape C) :
    Bar.Diagram.NatMap ((diagram T S).reindex (erase S)) (diagram T S) where
  val a :=
    ⟨fun v => ⟨_,lands (rises a) (factors a) v.val⟩,
      fun u v => Subtype.ext ((T.act (contraction a)).natural u v.val)⟩
  natural f v := Subtype.ext ((T.comp _ _ _).trans
    ((congrArg (fun u => (T.act u).app v.val) (square f)).trans (T.comp _ _ _).symm))

def expandMap (T : Pre (wreath C)) (S : Shape C) :
    Bar.Diagram.NatMap ((diagram T S).reindex (erase S)) ((diagram T S).reindex (expand S)) where
  val a :=
    ⟨fun v => ⟨_,lands (a := added a) (p := project a) (rises a) rfl v.val⟩,
      fun u v => Subtype.ext ((T.act (project a)).natural u v.val)⟩
  natural f v := Subtype.ext ((T.comp _ _ _).trans
    ((congrArg (fun u => (T.act u).app v.val) (projection f).symm).trans (T.comp _ _ _).symm))

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
