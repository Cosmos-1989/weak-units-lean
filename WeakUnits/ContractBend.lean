module
public import WeakUnits.MarkedBend

@[expose] public section

/-! # Contracting the marked arrow square along the time coordinate -/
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

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

open Bisimplex (diag diagMap)
open Bisimplex.Constant (initial fixed)
open Transport (side admits)
open Pasting.Fork (Pair)

open Change (corners tips atTips match_tips withTips alongTips FixedEquiv)
open Pasting (SimpIso)
open Pasting.Arc (fibre)

namespace Bend
open Outer (Tri legMap dom one)
open Pasting.Cylinder (const meet)
variable {T : Pre (wreath C)}

theorem read_ok (k : SegalFibrant B₀.wreathSystem T)
    {z : (arr (model T)).obj n} (h : Sound z) (p : Arrow 1 1) (v : Arrow 1 n) (u : Arrow 0 n) :
    Invertible (ground T) (readAt z p v u) := by
  by_cases e : p.first = p.last
  · have d : p = const (⟨p.first,Nat.lt_succ_of_le (p.bound 0 (Nat.zero_le _))⟩ : Fin 2) 1 :=
      arrow_ext rfl e.symm
    rw [d]
    exact side_ok _ _ _ _
  have l := p.first_le
  have r := p.last_le
  have i : p.first ≤ p.last := p.low 1 (Nat.le_refl _)
  obtain rfl : p = Arrow.ident 1 := arrow_ext (show p.first = 0 by omega) (show p.last = 1 by omega)
  exact Outer.Action.is_product (Boundary.good k (outer C)) (triangle_of z v u)
    (cross_ok k h _ _) (side_ok _ _ _ _)

def slide (C : Cat) (t : Arrow n 1) : NatMap (board (I C) n) (board (I C) n) where
  app y := (Theta.lift _ (meet y.1.outer (y.2.comp t)),y.2)
  natural _ _ := Prod.ext (horizontal_ext rfl) rfl

def bend (k : SegalFibrant B₀.wreathSystem T) (z : (arr (model T)).obj n)
    (h : Sound z) (t : Arrow n 1) : (arr (model T)).obj n :=
  ⟨along (slide C t) z.val,fun g v u => read_ok k h
    (meet (mul ((wreath C).last (I C)) g).outer (v.comp t)) v u⟩

variable {z : (arr (model T)).obj n} (k : SegalFibrant B₀.wreathSystem T) (h : Sound z)

theorem starts : bend k z h (const 0 n) = (one (model T)).app ((dom (model T)).app z) := by
  apply Subtype.ext
  apply Label.ext
  intro A s _
  refine z.val.congr _ _ (Prod.ext (horizontal_ext ?_) rfl)
  exact Pasting.Cylinder.meet_zero _

theorem ends : bend k z h (const 1 n) = z := by
  apply Subtype.ext
  apply Label.ext
  intro A s _
  refine z.val.congr _ _ (Prod.ext (horizontal_ext ?_) rfl)
  exact Pasting.Cylinder.meet_one _

theorem natural (u : Arrow m n) (t : Arrow n 1)
    (l : Sound ((arr (model T)).act u z)) :
    bend k ((arr (model T)).act u z) l (u.comp t) = (arr (model T)).act u (bend k z h t) := rfl

end Bend

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
