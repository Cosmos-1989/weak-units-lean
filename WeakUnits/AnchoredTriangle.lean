module
public import WeakUnits.SlotIsomorphism

@[expose] public section

/-! # Reading variable and prescribed legs of a triangle over fixed vertices -/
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

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

namespace Param
open Unital.Repetition (ground)
variable {a b c d : (ob X).obj 0} {R : Shape C}

open Pasting.Arc (fibre)
open Pasting.Lifting (onFibre Qualified)
variable {I J : Sieve R} {w : Hom (susp x) R}

variable {e : Hom (susp C.pt) R} {t : Hom (rep x 2) R}

def third (z : (Site.space I X).obj 0) (t : Hom (rep x 2) R) :
    Map (Slot.Fix z) (X.obj (rep x 2)) :=
  (fibre (Site.evaluate X I) z).incl.thenMap (X.act t)

theorem leg_view (z : (Site.space I X).obj 0) (s : Slot I J w)
    {j : Side} (v : Theta.mul (leg x j) t = w) :
    (family X (Slot.Fix z)).res (leg x j) (third z t) = raw (s.project z) :=
  Pasting.Map.ext fun y => (X.comp _ _ y.val).trans (congrArg (fun a => (X.act a).app y.val) v)

def prescribed (z : (Site.space I X).obj 0) (h : I.has e)
    (l : z.val _ (I.stable (source C.pt) h) = a) (r : z.val _ (I.stable (target C.pt) h) = b) :
    Vertex X a b :=
  ⟨z.val e h,(z.natural _ _ h).symm.trans (l.trans ((ob X).constant_zero a).symm),
    (z.natural _ _ h).symm.trans (r.trans ((ob X).constant_zero b).symm)⟩

theorem leg_fixed (z : (Site.space I X).obj 0) (h : I.has e) {j : Side}
    (v : Theta.mul (leg x j) t = Theta.mul (up (C.last x)) e)
    (l : z.val _ (I.stable (source C.pt) h) = a) (r : z.val _ (I.stable (target C.pt) h) = b) :
    (family X (Slot.Fix z)).res (leg x j) (third z t) =
      raw (fixed x (prescribed z h l r) (Slot.Fix z)) := by
  apply Pasting.Map.ext
  intro n y
  have eq : (X.act e).app y.val = (arr X).constant (z.val e h) n :=
    Label.at_eq y.property e h
  exact (X.comp _ _ y.val).trans ((congrArg (fun f => (X.act f).app y.val) v).trans
    ((X.comp _ _ y.val).symm.trans ((congrArg (X.act (up (C.last x))).app eq).trans
    (constant_act _ _ _))))

theorem project_as (z : (Site.space I X).obj 0) (s : Slot I J w)
    (k : Exact X J (full _)) (l : s.start z = a) (r : s.stop z = b) :
    ∃ f : Map (Slot.Fix z) (Room X x a b), TrivialFibration f ∧ raw f = raw (s.project z) := by
  subst a b
  exact ⟨s.project z,s.project_trivial k z,rfl⟩

theorem qualify (s : Slot I J w) (k : InjectiveFibrant X)
    (P : (Site.space I X).obj 0 → Prop) (u : ∀ z, P z → HEquiv (s.project z)) :
    Qualified (Site.evaluate X J) (fun y => P ((Site.select X s.old).app y)) :=
  Pasting.Lifting.by_fibres (Site.evaluate_fib k _) (Site.select_fib k _)
    (fun z h => HEquiv.cancel_right (HEquiv.of_trivial (s.trivial z)) (u z h))

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
