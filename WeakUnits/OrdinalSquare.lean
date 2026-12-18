module
public import WeakUnits.ExpandedOrdinal

@[expose] public section

/-! # Functoriality of simultaneous insertion over commuting squares of ordinals -/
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
namespace Ordinal
noncomputable section
variable {l t d : Nat}

variable {p : Arrow m n} {q : Arrow k l} {r : Arrow t d}

structure Square (p : Arrow m n) (q : Arrow k l) where
  top : Arrow m k
  bottom : Arrow n l
  first : Increasing top
  second : Increasing bottom
  comm : top.comp q = p.comp bottom

namespace Square
variable (s : Square p q)

def both : Copies m n → Copies k l
  | .inl i => .inl (atVertex s.top i)
  | .inr i => .inr (atVertex s.bottom i)

theorem covers (x : Copies m n) : group q (s.both x) = atVertex s.bottom (group p x) := by
  cases x with
  | inl i => exact congrArg (fun a => atVertex a i) s.comm
  | inr i => rfl

theorem pos {x y : Copies m n} (h : position x < position y) :
    position (s.both x) < position (s.both y) := by
  cases x <;> cases y <;> simp only [position,both] at h ⊢
  · exact Nat.succ_lt_succ (lt s.first (Nat.lt_of_succ_lt_succ h))
  · omega
  · omega
  · omega

theorem rising {x y : Copies m n} (h : key p x < key p y) :
    key q (s.both x) < key q (s.both y) := by
  rw [lex] at h ⊢
  rw [covers,covers]
  rcases h with h|⟨g,h⟩
  · exact .inl (lt s.second h)
  exact .inr ⟨congrArg _ g,s.pos h⟩

def lifted : Arrow (size p) (size q) :=
  arrowOf (fun i => put q (s.both ((order p).decode i))) (by
    intro i j h
    apply ((order q).order _ _).mpr
    apply s.rising
    apply ((order p).order _ _).mp
    rw [(order p).right,(order p).right]
    exact h)

theorem inc : Increasing s.lifted := arrowOf_inc _ _

theorem at_put (x : Copies m n) :
    atVertex s.lifted (put p x) = put q (s.both x) :=
  congrArg (fun z => put q (s.both z)) ((order p).left x)

theorem upper : (old p).comp s.lifted = s.top.comp (old q) :=
  by_vtx fun i => s.at_put (.inl i)

theorem lower : (fresh p).comp s.lifted = s.bottom.comp (fresh q) :=
  by_vtx fun i => s.at_put (.inr i)

theorem projects : s.lifted.comp (down q) = (down p).comp s.bottom := by
  apply by_vtx
  intro i
  rw [← (order p).right i]
  let v := (order p).decode i
  exact (congrArg (atVertex (down q)) (s.at_put v)).trans
    ((down_at q _).trans ((s.covers v).trans (congrArg (atVertex s.bottom) (down_at p v)).symm))

theorem ext {u v : Arrow (size p) k}
    (a : (old p).comp u = (old p).comp v) (b : (fresh p).comp u = (fresh p).comp v) : u = v := by
  apply by_vtx
  intro i
  have aux (t : Copies m n) : atVertex u (put p t) = atVertex v (put p t) := by
    cases t with
    | inl i => exact congrArg (fun f => atVertex f i) a
    | inr i => exact congrArg (fun f => atVertex f i) b
  exact (order p).right i ▸ aux ((order p).decode i)

end Square
end
end Ordinal
end Unital

end Positive
end WeakUnits.Theta
