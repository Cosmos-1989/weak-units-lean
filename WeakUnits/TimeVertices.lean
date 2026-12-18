module
public import WeakUnits.TimeBorder

@[expose] public section

/-! # Simultaneous restriction to all vertices of a wreath shape -/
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

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

abbrev represent (S : Shape C) := yo (C := wreath C) S
abbrev vertices (S : Shape C) := Site.discrete (wreath C) (Vtx S.len)

def points (S : Shape C) : NatMap (vertices S) (represent S) where
  app t := Strings.atVertex _ t.val (Nat.le_of_lt_succ t.isLt)
  natural := by
    intro A D f t
    let u := Strings.vertex S t.val (Nat.le_of_lt_succ t.isLt)
    exact (congrArg (fun g => mul g u) ((wreath C).unique (mul f ((wreath C).last D))).symm).trans
      (Theta.assoc f ((wreath C).last D) u)

theorem point_mono (S : Shape C) (A) : Function.Injective (@(points S).app A) :=
  fun _ _ e => Fin.ext (congrArg (fun g : Hom A S => g.outer.first) e)

def repeats (S : Shape C) (U : Pasting.Sub (simplex m)) :
    Attachment (strip (vertices S) U) (full _) (fun _ : Vtx S.len => board (pt C) m)
      (fun _ => timePart (pt C) U) where
  atCell i := ⟨fun p => (i,p.2),fun _ _ => rfl⟩
  old := top _
  land _ _ := trivial
  boundary _ _ := Iff.rfl
  cover := fun {_} p _ _ => ⟨p.1,((wreath C).last _,p.2),rfl⟩
  separate := by
    intro A i j f g _ _ e
    have b : i = j := congrArg (fun u : (times (vertices S) m).obj A => u.1) e
    subst j
    have h : f = g := Prod.ext (((wreath C).unique f.1).trans ((wreath C).unique g.1).symm)
      (congrArg (fun u : (times (vertices S) m).obj A => u.2) e)
    subst g
    rfl

abbrev projection (S : Shape C) (T : Pre (wreath C)) := atBase (points S) T

theorem vertex_injective (S : Shape C) (k : InjectiveFibrant T) : Bisimplex.Injective (projection S T) :=
  injective (points S) (point_mono S) k

theorem relative_test (S : Shape C) (k : InjectiveFibrant T)
    (h : ∀ A : Shape C, Exact T (timePart A U) (full _)) :
    Exact T (border (points S) U) (full _) :=
  relative (point_mono S) k ((repeats S U).exact fun _ => h _) (h S)

theorem vertex_inner (S : Shape C) (k : SegalFibrant B₀.wreathSystem T)
    (n) (l : 0 < i) (w : i < m) :
    Pasting.Lifts (rowMap (projection S T) n) (Pasting.Horn.includeHorn m i) :=
  lifts (point_mono S) _ (relative_test S k.injective (fun A => inner_horn k A l w)) n

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
