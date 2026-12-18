module
public import WeakUnits.AdjoinMotion

@[expose] public section

/-! # The inclusion of each positive latching space is a homotopy equivalence -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

namespace Constant
open Skeleta (sk Onto)
open Track (line mono frame along cylinder)
open Cylinder (const)
noncomputable section

def build (h : ∀ m, TrivialFibration (initial X m)) : (m : Nat) → Motion X m
  | 0 => vacant X
  | k+1 => (Classical.choice (one (h k) (build h k))).next

theorem represent {K : Simp} {x : K.obj m} (h : (sk K k).has x) :
    ∃ l, l < k ∧ ∃ (u : Arrow m l) (y : K.obj l), Onto u ∧ K.act u y = x := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ h.choose_spec.1).elim
  | succ k ih =>
    by_cases e : (sk K k).has x
    · obtain ⟨l,v,t⟩ := ih e
      exact ⟨l,Nat.lt_succ_of_lt v,t⟩
    obtain ⟨y,u,_,a,t⟩ := Skeleta.generate h e
    exact ⟨k,Nat.lt_succ_self _,u,y,a,t⟩

theorem Motion.keeps (H : Motion X k) (x : (X.obj m).obj n)
    (h : (low X m k).has x) (t : Arrow n 1) :
    (low X m k).has ((H.run m).val (x,t) h) := by
  obtain ⟨l,b,u,y,w,rfl⟩ := represent (K := row X n) h
  have d : (low X l k).has y := ⟨l,b,_,_,X.ident _⟩
  exact ⟨l,b,u,_,(H.deg u w y d t).symm⟩

def retract (X : Pre delta) (h : 0 < k) (m) : Map (X.obj m) (low X m k).toSimp where
  app x := ⟨(project X m).app x,⟨0,h,Arrow.drop m,(initial X m).app x,rfl⟩⟩
  natural u x := Subtype.ext ((project X m).natural u x)

def Motion.restricted (H : Motion X k) (h : 0 < k) (m) :
    Homotopy ((low X m k).incl.thenMap (retract X h m)) (identity _) where
  run x t := ⟨_,H.keeps x.val x.property t⟩
  natural u x t := Subtype.ext ((H.run m).natural u (x.val,t) x.property)
  start x := Subtype.ext (H.start x.val x.property)
  finish x := Subtype.ext (H.finish x.val x.property)

theorem inclusion (h : ∀ m, TrivialFibration (initial X m)) (l : 0 < k) :
    HEquiv (low X k k).incl := by
  let H := build h k
  obtain ⟨r⟩ := one (h k) H
  exact ⟨retract X l _,.step (H.restricted l k),.step r.hom⟩

end
end Constant

end Bisimplex
end WeakUnits.Theta
