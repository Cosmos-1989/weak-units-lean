module
public import WeakUnits.SquareTiles

@[expose] public section

/-! # Cartesian restriction to an interval of horizontal vertices -/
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

namespace Transport
open Square (pieces)
open Repetition (ground)
variable {U V : Sub (simplex m)} {G H L : Part (board S m)}

structure Window (S : Shape C) (a n : Nat) where
  domain : Shape C
  arrow : Hom domain S
  width : domain.len = n
  offset : ∀ i h, arrow.outer.atV i h = a + i
  mono : ∀ {A} {f g : Hom A domain}, mul f arrow = mul g arrow → f = g
  lift : ∀ {A} (f : Hom A S), a ≤ f.outer.first → f.outer.last ≤ a+n →
    ∃ g, mul g arrow = f

open Support.Wreath (reindex)
variable {a : Nat}

theorem window (B₀ : Support C) (e : a + n ≤ S.len) : Nonempty (Window S a n) := by
  let b : Arrow n S.len := Arrow.shift a e
  have hb : Support.Ordinal.Inert b := fun _ _ => rfl
  let v := fun j => Classical.choose (Support.Ordinal.covers hb j)
  have tgt (j) : Cross b j (v j) := Classical.choose_spec (Support.Ordinal.covers hb j)
  have un (j k) (h : Cross b j k) : v j = k :=
    Fin.ext ((Support.Ordinal.pos hb (tgt j)).trans (Support.Ordinal.pos hb h).symm)
  let R : Shape C := ⟨n,fun j => S.slot (v j)⟩
  let f : Hom R S := ⟨b,fun j k h => (un j k h) ▸ C.unit (S.slot (v j))⟩
  have inert : Support.Wreath.Inert B₀ f := by
    refine ⟨hb,?_⟩
    intro j k h
    obtain rfl := un j k h
    exact B₀.inert_id _
  refine ⟨⟨R,f,rfl,fun _ _ => rfl,fun h => Support.Wreath.mono B₀ inert h,?_⟩⟩
  intro A g l t
  let r : Arrow A.len n :=
    ⟨fun i hi => g.outer.atV i hi - a,fun i hi => by have := g.outer.high i hi; omega,
      fun i j hi hj w => Nat.sub_le_sub_right (g.outer.mono i j hi hj w) a⟩
  have eq : r.comp b = g.outer := Arrow.ext fun i h =>
    Nat.add_sub_of_le (Nat.le_trans l (g.outer.low i h))
  let y : Hom A R :=
    ⟨r,fun i j h => g.inner i (v j) (reindex eq (compose_cross h (tgt j)))⟩
  refine ⟨y,Hom.ext eq ?_⟩
  intro i k h _
  obtain ⟨j,w,q⟩ := split_cross (f := r) (g := b) h
  obtain rfl := un j k q
  exact (component y f _ _ _ w q h).trans (C.right _)

def Window.map (s : Window S a n) (m) : NatMap (board s.domain m) (board S m) where
  app t := (mul t.1 s.arrow,t.2)
  natural _ _ := Prod.ext (Theta.assoc _ _ _) rfl

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
