module
public import WeakUnits.RepetitionMark

@[expose] public section

/-! # Reduction of outer unitality to a single calculation on padded shapes -/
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

def fill (T : Pre (wreath C)) {p : Hom (shape a) D} {d : Hom D S} (l : Increasing d.outer)
    (e : mul p d = arrow a) : Map (T.obj D) (sub T a).toSimp where
  app x := ⟨_,lands l e x⟩
  natural u x := Subtype.ext ((T.act p).natural u x)

def PadTest (T : Pre (wreath C)) : Prop :=
  ∀ {S D : Shape C} (a : Term S) (p : Hom (shape a) D) (d : Hom D S),
    Padded p → ∀ (l : Increasing d.outer) (e : mul p d = arrow a), HEquiv (fill T l e)

def unwrap (T : Pre (wreath C)) (h : Increasing (arrow a).outer) :
    Pasting.SimpIso (sub T a).toSimp (T.obj a.src) :=
  ⟨(sub T a).incl,⟨fun t => ⟨_,entire h t⟩,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem extra_equiv (k : PadTest T) (a : Term S) : HEquiv ((expandMap T S).val a) :=
  (HEquiv.of_iso (unwrap (a := core a) T (rises a))).comp
    (k (added a) (project a) (tailMap a) (padded a) (rises a) rfl)

theorem contracting (k : PadTest T) (h : ∀ x, KanObject (T.obj x)) (S : Shape C) :
    Homotopic (((diagram T S).restrict (erase S)).thenMap (reduceMap T S).onLimit)
      (Pasting.identity (diagram T S).limit) := by
  apply Bar.Diagram.Deform.projection (oldToNew S) (coreToNew S) _ (expandMap T S)
    (fun a => Pasting.ComponentsOf.kan (closed _ _ _) (h a.src)) (extra_equiv k)
  · intro a n t
    exact Subtype.ext ((T.comp _ _ _).trans
      (congrArg (fun z => (T.act z).app t.val) (existing_eq a)))
  intro a n t
  exact Subtype.ext ((T.comp _ _ _).trans
    ((congrArg (fun z => (T.act z).app t.val) (inserted_eq a)).trans (T.ident _)))

theorem representable (k : PadTest T) (h : ∀ x, KanObject (T.obj x)) (S : Shape C) :
    HEquiv (cone (outer C) (disk C) T S) := by
  let i := unwrap (a := top S) T (Increasing.ident _)
  apply HEquiv.cancel_left (HEquiv.of_iso i)
  apply Bar.Diagram.Deform.criterion (reduceMap T S) (face S) _ (contracting k h S)
  · exact Pasting.Map.ext fun t => Subtype.ext ((T.ident _).trans ((T.obj _).ident _))
  intro n t m q u
  exact Subtype.ext ((congrArg (fun f => (T.act f).app ((T.obj _).act u t.val))
    (factors q.first).symm).trans (T.comp _ _ _).symm)

theorem restrict (k : PadTest T) (h : InjectiveFibrant T) (X : Pre (wreath C)) :
    HEquiv (restrictMarked (outer C) (disk C) X T) :=
  restriction_equiv _ _ h ((forms C).restrict_fibrant h) (representable k (object_kan h))

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
