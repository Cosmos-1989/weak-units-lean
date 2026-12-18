module
public import WeakUnits.HornDeformation
public import WeakUnits.PrismOrdinals

@[expose] public section

/-! # The simplices of an ordinal cylinder and their order from either end -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

open Theta.Positive.Unital.Prism (duplicate time add_time)
open Skeleta (boundary)
open Track (slab line endAt)
variable {s : Bool} {v : Arrow m n} {t : Arrow m 1}

def offset (s : Bool) (j : Nat) := if s then j+1 else j

def test (s : Bool) (j a b : Nat) := if s then b = 0 → a < j else b = 1 → j ≤ a

def stage (n : Nat) (s : Bool) (j : Nat) : Sub (slab (simplex n)) where
  has x := (boundary n).has x.1 ∨ ∀ a ha, test s j (x.1.atV a ha) (x.2.atV a ha)
  stable u _ h := h.imp (fun g => (boundary _).stable u g)
    (fun l a ha => l _ (u.bound a ha))

def tile (n j : Nat) : Map (simplex (n+1)) (slab (simplex n)) where
  app u := (u.comp (duplicate n j),u.comp (time (n+1) j))
  natural _ _ := rfl

theorem grow (s : Bool) : Below (stage n s (offset (!s) j)) (stage n s (offset s j)) := by
  intro m x h
  refine h.imp_right (fun k a l => ?_)
  have := k a l
  cases s <;> simp only [test,offset,Bool.not_false,Bool.not_true,ite_true,ite_false,
    Bool.false_eq_true] at * <;> omega

theorem hit (s : Bool) (j : Nat) (u : Arrow m (n+1)) :
    (stage n s (offset s j)).has ((tile n j).app u) := by
  refine .inr (fun x h => ?_)
  change test _ _ ((duplicate n j).atV _ (u.bound x h)) ((time (n+1) j).atV _ (u.bound x h))
  cases s <;> simp only [test,offset,duplicate,time,ite_true,ite_false,Bool.false_eq_true] <;>
    split <;> omega

def sum (v : Arrow m n) (t : Arrow m 1) : Arrow m (n+1) where
  atV a l := v.atV a l + t.atV a l
  bound a l := Nat.add_le_add (v.bound a l) (t.bound a l)
  mono a b l r w := Nat.add_le_add (v.mono a b l r w) (t.mono a b l r w)

theorem left (h : j ≤ n) (u : Arrow m (n+1)) :
    sum ((tile n j).app u).1 ((tile n j).app u).2 = u :=
  Arrow.ext fun a ha => add_time h _ (u.bound a ha)

theorem right (h : j ≤ n) (p : ∀ a l, t.atV a l = 0 → v.atV a l ≤ j)
    (q : ∀ a l, t.atV a l = 1 → j ≤ v.atV a l) :
    (tile n j).app (sum v t) = (v,t) := by
  refine Prod.ext (Arrow.ext fun a l => ?_) (Arrow.ext fun a l => ?_)
  all_goals
    have := v.bound a l
    have := t.bound a l
    have := p a l
    have := q a l
    simp only [tile,Arrow.comp,duplicate,time,sum]
    split <;> omega

end Horn
end WeakUnits.Pasting
