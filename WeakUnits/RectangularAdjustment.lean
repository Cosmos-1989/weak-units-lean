module
public import WeakUnits.ShortPair
public import WeakUnits.WeakRightExtension

@[expose] public section

/-! # Adjusting a comparison on all object and mapping shapes at once -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

noncomputable section
namespace Short
variable {P Q R G : Space W.step} {S A B : Shape C}

open Rect
variable {L : Space (inj V)} (p : Pair P Q)
  (a : Mor (P.pull (next F)) L) (c : Mor (Q.pull (next F)) L)

def Agrees : Prop :=
  ∀ (r : D.Obj) (b : Nat) (l : b ≤ 1),
    a.val (b,r) = (send p (block b (F.obj r)) l).thenMap (c.val (b,r))

theorem rectangle (h : Agrees p a c) :
    (inc P).seq ((Ran.unit (next F) P).seq (Ran.map (next F) a)) =
      (restrictPair p).seq ((Ran.unit (next F) Q).seq (Ran.map (next F) c)) := by
  have e : ((inc P).pull (next F)).seq a = ((restrictPair p).pull (next F)).seq c := by
    apply Mor.ext
    rintro ⟨b,r⟩ n t
    change (a.val (b,r)).app t.val = _
    rw [h r b t.property]
    rfl
  change ((inc P).seq (Ran.unit (next F) P)).seq (Ran.map (next F) a) =
    ((restrictPair p).seq (Ran.unit (next F) Q)).seq (Ran.map (next F) c)
  rw [← Ran.unit_natural,← Ran.unit_natural]
  change (Ran.unit (next F) (obj P)).seq (Ran.map (next F) (((inc P).pull (next F)).seq a)) =
    (Ran.unit (next F) (obj P)).seq (Ran.map (next F) (((restrictPair p).pull (next F)).seq c))
  rw [e]

def Exact (p : Pair P Q) (v : Mor Q R) (q : Mor P R) : Prop :=
  q.val (pt C) = p.v.thenMap (v.val (pt C)) ∧
    ∀ t, q.val (susp t) = (p.e t).thenMap (v.val (susp t))

theorem exact_of_cut {v : Mor Q R} {q : Mor P R}
    (h : (inc P).seq q = (restrictPair p).seq v) : Exact p v q := by
  have u (S : Shape C) (l : S.len ≤ 1) : q.val S = (send p S l).thenMap (v.val S) := by
    apply Map.ext
    intro n t
    exact congrArg (fun g : Mor (obj P) R => (g.val S).app (m := n) ⟨t,l⟩) h
  constructor
  · erw [u _ (Nat.zero_le 1),zero p]
  · intro t
    erw [u _ (Nat.le_refl 1),one p t]

theorem adjust (h : Agrees p a c) (w : c.Weak)
    (d : (Ran.unit (next F) Q).Weak)
    (l : ∀ t, KanObject (Q.obj t)) (r : ∀ t, KanObject (L.obj t))
    (k : Fibrant R) (v : Mor Q R) : ∃ q : Mor P R, Exact p v q := by
  have g : (Ran.map (next F) c).Weak :=
    Ran.map_weak c (fun t => l ((next F).obj t)) r w
  obtain ⟨q,u⟩ := Adjustment.square _ (mono P) k _ _ _
    (fun t => (d t).comp (g t)) (rectangle p a c h) v
  exact ⟨q,exact_of_cut p u⟩

end Short
end

end Positive
end WeakUnits.Theta
