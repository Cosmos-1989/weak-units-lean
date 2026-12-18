module
public import WeakUnits.SpineRestoration

@[expose] public section

/-! # Outer unital restriction into complete Segal objects -/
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

open Pasting.Track (slab plug stationary)
open Outer (ob arr one dom cod)

theorem marking (T : Pre (wreath C)) (f : Hom (susp x) (shape a))
    (v : (outer C).has f) (g : x = C.pt) (t : Hom (pt C) S)
    (w : mul f (arrow a) = mul ((wreath C).last (susp x)) t) :
    Marked T x ((sub T a).incl.thenMap (T.act f)) := by
  subst x
  exact fun u => u.property () t ⟨f,v,w⟩

theorem shifts {p : Hom (shape a) D} {d : Hom D S} (h : Padded p)
    (e : mul p d = arrow a) (T : Pre (wreath C)) :
    (read T (shape a) (sub T a).incl).Shifts p := by
  intro i l
  let b := atVertex p.outer i.castSucc
  let u := vertex D b.val (Nat.le_of_lt_succ b.isLt)
  refine ⟨h.dropped i l,marking T (column (shape a) i) (Boundary.column_mem _ _ _)
    (h.dropped i l) (mul u d) ?_⟩
  rw [← e,← Theta.assoc,drop_column l]
  exact Theta.assoc _ u d

theorem padding (k : Adequate T) : PadTest T := by
  intro S D a p d h l e
  let K := (sub T a).toSimp
  let f := fill T l e
  obtain ⟨s,y⟩ := split h
  let r := (sub T a).incl.thenMap (T.act s)
  have z : f.thenMap r = Pasting.identity (T.obj D) :=
    Pasting.Map.ext fun t => (T.comp _ _ _).trans
      ((congrArg (fun g => (T.act g).app t) y).trans (T.ident _))
  obtain ⟨v,w⟩ := Row.retract k h.toCompressed (sub T a).incl (shifts h e T)
  have q := Pasting.ComponentsOf.homotopic (S := Pasting.full K)
    w (closed _ _ a) (fun {_} {t} _ => t.property) (fun _ => lands l e _)
  let b : Map K (Pasting.full K).toSimp := ⟨fun t => ⟨t,trivial⟩,fun _ _ => rfl⟩
  have o : Homotopic (v.thenMap f) (Pasting.identity K) := (q.pre b).symm
  have m : Homotopic (v.thenMap (f.thenMap r)) r := o.post r
  rw [z] at m
  exact ⟨r,.of_eq z,(m.symm.post f).trans o⟩

theorem outer_unitality {Y : Pre (theta (n+1))} (k : Outer.CompleteSegal Y)
    (X : Pre (theta (n+1))) :
    HEquiv (restrictMarked (outer (theta n)) (disk (theta n)) X Y) :=
  restrict (padding (adequate k)) k.fibrant.injective X

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
