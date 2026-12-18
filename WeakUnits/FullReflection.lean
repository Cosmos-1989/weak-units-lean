module
public import WeakUnits.ProductMarking
public import WeakUnits.CompleteFamily

@[expose] public section

/-! # Full subfamilies reflect degeneracy components at every globe -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Transport
variable {Y : Pre (wreath C)} {R : Simp} {B : Boundary (restrict W.step Y) R}
    (p : Transform X Y)
    {f g : (arr X).obj 0}

open Pasting.Degeneracy (Full)
open Disks (globes)
open Boundary (Marked)

theorem reflect {Y X : Pre (theta n)} {B : Boundary (restrict (site n) Y) R}
    (p : Transform X Y) (k : CompleteFamily B)
    (w : ∀ x, Full (p.val x) (B.proj x)) (i : Fin n)
    (t : (X.obj ((globes n).upper i)).obj m) (h : Marked Y i ((p.val _).app t)) :
    Marked X i t := by
  induction n generalizing R with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      have j := Pasting.Degeneracy.test (w _)
        (square (C := theta n) p) (vertical k.good k.complete.first)
      exact (j.2 t).mpr h
    | succ i =>
      exact ih (X := under X) (Y := under Y) (underMap p) k.next (full_under p w) i t h

variable {S : Support C}

theorem full_pair (a b : (ob X).obj 0) (x : C.Obj) :
    Full ((Action.forget a b).val x) (A.suspended.proj x) := by
  refine ⟨fun _ _ _ h => Subtype.ext h,?_⟩
  intro n t v e
  exact ⟨⟨v,(congrArg Boundary.Pair.left e).trans t.property.1,
    (congrArg Boundary.Pair.right e).trans t.property.2⟩,rfl⟩

theorem lift_at_source (k : B.Good S.wreathSystem)
    (w : ∀ x, Full (p.val x) (B.proj x)) (x : C.Obj) (t : (Y.obj (susp x)).obj n)
    (a : (ob X).obj n) (h : (Y.act (Strings.source x)).app t = (p.val (pt C)).app a) :
    ∃ u, (p.val (susp x)).app u = t := by
  let f := (wreath C).last (susp x)
  apply (w _).includeFibre ((X.act f).app a) t
  exact (k.allMaps (Strings.source x) _).symm.trans ((congrArg (B.proj (pt C)).app h).trans
    ((k.allMaps f _).symm.trans (congrArg (B.proj (susp x)).app (p.natural f a).symm)))
end Transport
end
end Outer

end Positive
end WeakUnits.Theta
