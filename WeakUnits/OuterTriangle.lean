module
public import WeakUnits.AnchoredTriangle

@[expose] public section

/-! # Relative extension across an outer triangle with an invertible prescribed leg -/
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

variable {e : Hom (susp C.pt) R} {t : Hom (rep x 2) R} {D : Sieve R}

theorem left_horn (k : SegalFibrant S.wreathSystem X)
    (h : I.has e) (s : Slot I J (Theta.mul (leg x .snd) t))
    (d : Slot I D (Theta.mul (leg x .out) t))
    (v : Theta.mul (leg x .fst) t = Theta.mul (up (C.last x)) e)
    (g : Exact X J (full _)) :
    Qualified (Site.evaluate X D) (fun y => Invertible (ground X) (y.val e (d.old e h))) := by
  apply qualify d k.injective (fun z => Invertible (ground X) (z.val e h))
  intro z m
  have a : t.outer.atV 0 (by simp [rep]) = e.outer.first :=
    congrArg (fun u => Hom.outer u |>.first) v
  have b : t.outer.atV 1 (by simp [rep]) = e.outer.last :=
    congrArg (fun u => Hom.outer u |>.last) v
  have l : z.val _ (I.stable (source C.pt) h) = d.start z :=
    z.congr _ _ (point_one a.symm)
  have r : z.val _ (I.stable (target C.pt) h) = s.start z :=
    z.congr _ _ (point_one b.symm)
  have q : s.stop z = d.stop z := z.congr _ _ (point_one rfl)
  obtain ⟨f,tf,u⟩ := project_as z s g rfl q
  exact left_span (Boundary.good k (Unital.outer C)) (u := prescribed z h l r) m
    ⟨third z t,leg_fixed z h v l r,(leg_view z s rfl).trans u.symm,leg_view z d rfl⟩ tf

theorem right_horn (k : SegalFibrant S.wreathSystem X)
    (h : I.has e) (s : Slot I J (Theta.mul (leg x .fst) t))
    (d : Slot I D (Theta.mul (leg x .out) t))
    (v : Theta.mul (leg x .snd) t = Theta.mul (up (C.last x)) e)
    (g : Exact X J (full _)) :
    Qualified (Site.evaluate X D) (fun y => Invertible (ground X) (y.val e (d.old e h))) := by
  apply qualify d k.injective (fun z => Invertible (ground X) (z.val e h))
  intro z m
  have a : t.outer.atV 1 (by simp [rep]) = e.outer.first :=
    congrArg (fun u => Hom.outer u |>.first) v
  have b : t.outer.atV 2 (by simp [rep]) = e.outer.last :=
    congrArg (fun u => Hom.outer u |>.last) v
  have l : z.val _ (I.stable (source C.pt) h) = s.stop z :=
    z.congr _ _ (point_one a.symm)
  have r : z.val _ (I.stable (target C.pt) h) = d.stop z :=
    z.congr _ _ (point_one b.symm)
  have q : s.start z = d.start z := z.congr _ _ (point_one rfl)
  obtain ⟨f,tf,u⟩ := project_as z s g q rfl
  exact right_span (Boundary.good k (Unital.outer C)) (u := prescribed z h l r) m
    ⟨third z t,(leg_view z s rfl).trans u.symm,leg_fixed z h v l r,leg_view z d rfl⟩ tf

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
