module
public import WeakUnits.ParameterizedProduct

@[expose] public section

/-! # Congruence of composition along a simplicial homotopy -/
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

variable {f f' : Map K (Room X x a b)} {g g' : Map K (Room X x b c)} {r r' : Map K (Room X x a c)}

variable (s : Section X x)

def zip {U V : Simp} (a : Map K U) (b : Map K V) : Map K (Theta.times U V) :=
  ⟨fun t => (a.app t,b.app t),fun u t => Prod.ext (a.natural u t) (b.natural u t)⟩

def π₁ (U V : Simp) : Map (Theta.times U V) U := ⟨Prod.fst,fun _ _ => rfl⟩
def π₂ (U V : Simp) : Map (Theta.times U V) V := ⟨Prod.snd,fun _ _ => rfl⟩

def combine (s : Section X x) (a b c : (ob X).obj 0) :=
  mul s (π₁ (Room X x a b) (Room X x b c)) (π₂ _ _)

theorem unpair (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :
    mul s f g = (zip f g).thenMap (combine s a b c) :=
  mul_pre s (π₁ (Room X x a b) (Room X x b c))
    (π₂ (Room X x a b) (Room X x b c)) (zip f g)

theorem first_change (u : Homotopic f f') (g : Map K (Room X x b c)) :
    Homotopic (mul s f g) (mul s f' g) := by
  rw [unpair,unpair s f']
  apply Homotopic.post
  induction u with
  | step e => exact .step ⟨fun t i => (e.run t i,g.app t),
      fun w t i => Prod.ext (e.natural w t i) (g.natural w t),
      fun t => Prod.ext (e.start t) rfl,fun t => Prod.ext (e.finish t) rfl⟩
  | trans _ _ h k => exact h.trans k
  | symm _ h => exact h.symm

theorem second_change (f : Map K (Room X x a b)) (u : Homotopic g g') :
    Homotopic (mul s f g) (mul s f g') := by
  rw [unpair,unpair s f g']
  apply Homotopic.post
  induction u with
  | step e => exact .step ⟨fun t i => (f.app t,e.run t i),
      fun w t i => Prod.ext (f.natural w t) (e.natural w t i),
      fun t => Prod.ext rfl (e.start t),fun t => Prod.ext rfl (e.finish t)⟩
  | trans _ _ h k => exact h.trans k
  | symm _ h => exact h.symm

theorem compose (h : (ground X).Good S.wreathSystem) (m : Form f g r) (p : Form f' g' r')
    (u : Homotopic f f') (v : Homotopic g g') : Homotopic r r' := by
  obtain ⟨q⟩ := Pasting.TrivialFibration.contracts (h.spinal (rep x 2))
  exact (m.result q).symm.trans ((first_change q u g).trans
    ((second_change q f' v).trans (p.result q)))

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
