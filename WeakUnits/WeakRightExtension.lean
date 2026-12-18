module
public import WeakUnits.PositiveAdjustment
public import WeakUnits.RectangularUnit
public import WeakUnits.InvariantEnd

@[expose] public section

/-! # Homotopy right Kan extension and comparison with a dense diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Ran

theorem map_weak {L M : Space V} (a : Mor L M)
    (l : ∀ x, KanObject (L.obj x)) (r : ∀ x, KanObject (M.obj x)) (w : a.Weak) :
    (map F a).Weak := by
  intro x
  let p : Bar.Diagram.NatMap (value F L x) (value F M x) :=
    ⟨fun t => a.val t.src,fun g t => a.natural g.leg g.mem t⟩
  exact p.equiv (fun t => l t.src) (fun t => r t.src) (fun t => w t.src)

theorem unit_weak (a : Mor P Q)
    (l : ∀ x, KanObject (P.obj x)) (r : ∀ x, KanObject (Q.obj x))
    (w : a.Weak) (d : (unit F Q).Weak) : (unit F P).Weak := by
  intro x
  have v : (map F (a.pull F)).Weak :=
    map_weak _ (fun t => l (F.obj t)) (fun t => r (F.obj t)) (fun t => w (F.obj t))
  refine HEquiv.cancel_right (v x) ?_
  change HEquiv (((unit F P).seq (map F (a.pull F))).val x)
  rw [unit_natural]
  exact (w x).comp (d x)

end Ran

end Positive
end WeakUnits.Theta
