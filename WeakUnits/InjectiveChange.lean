module
public import WeakUnits.ShapeVertices
public import WeakUnits.VerticalLifting

@[expose] public section

/-! # Base change of the vertex space along a Kan fibration preserves injective fibrancy -/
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

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

open Pasting (PartialMap SimpIso)
open Pasting.Arc (fibre)
open Pasting.Families (pi)
open Repetition (ground)
open Bar.Diagram.NatMap (kan_seq)
variable {f : Transform X Y} {B₀ : Support C}

def firstTag : Map (ob (obj q)) V where
  app t := t.tag 0 0
  natural _ _ := rfl

theorem cap (t : (ob X).obj n) : (atV X (pt C) 0).app t = t :=
  (congrArg (fun u => (X.act u).app t)
    (((wreath C).unique (vertex (pt C) 0 (Nat.zero_le _))).trans
    ((wreath C).unique ((wreath C).unit (pt C))).symm)).trans (X.ident t)

theorem first_over (t : (ob (obj q)).obj n) :
    q.app ((firstTag q).app t) = ((forget q).val (pt C)).app t :=
  (t.atTag 0 0).trans (cap _)

def decorate (r : Transform Y X) (s : Map (ob Y) V)
    (e : s.thenMap q = r.val (pt C)) : Transform Y (obj q) where
  val S :=
    { app := fun t => ⟨(r.val S).app t,fun _ j => s.app ((atV Y S j).app t),
        fun _ j => (congrArg (fun p => Map.app p ((atV Y S j).app t)) e).trans (r.natural _ t)⟩
      natural := fun u t => Labels.ext ((r.val S).natural u t) fun _ j =>
        (congrArg s.app ((atV Y S j).natural u t)).trans (s.natural u _) }
  natural u t := Labels.ext (r.natural u t) fun _ j => congrArg s.app (atV_act u j t)

theorem determined {a b : Transform Y (obj q)} (h : a.thenMap (forget q) = b.thenMap (forget q))
    (l : (a.val (pt C)).thenMap (firstTag q) = (b.val (pt C)).thenMap (firstTag q)) :
    a = b := by
  apply Transform.ext
  intro S n t
  apply Labels.ext (SmallObject.apply_eq h t)
  intro i j
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  let u := vertex S j.val (Nat.le_of_lt_succ j.isLt)
  exact (congrArg (firstTag q).app (a.natural u t).symm).trans
    ((congrArg (fun p => Map.app p ((atV Y S j).app t)) l).trans
      (congrArg (firstTag q).app (b.natural u t)))

theorem injective (k : InjectiveFibrant X) (d : KanFibration q) :
    InjectiveFibrant (obj q) := by
  intro A B i u w a
  obtain ⟨r,h⟩ := k i u w (a.thenMap (forget q))
  obtain ⟨s,l,e⟩ := d.lift_monic (u (pt C)) (w (pt C))
    ((a.val (pt C)).thenMap (firstTag q)) (r.val (pt C))
    (Pasting.Map.ext fun t => (first_over q _).trans (SmallObject.apply_eq h t).symm)
  exact ⟨decorate q r s e,determined q h (Pasting.Map.ext fun t =>
    (congrArg s.app (cap _)).trans (congrArg (fun p => Map.app p t) l))⟩

end Change

end
end Unital

end Positive
end WeakUnits.Theta
