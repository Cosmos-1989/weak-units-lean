module
public import WeakUnits.DerivedAdjunction
public import WeakUnits.FunctionFibrations
public import WeakUnits.PositiveFibrant

@[expose] public section

/-! # Homotopy right extension of an objectwise Kan diagram is injectively fibrant -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

def Space.id (P : Space W) : Mor P P := ⟨fun _ => Pasting.identity _,fun _ _ _ => rfl⟩

def Mor.out (b : Mor Q R) (P : Space W) : Map (P.maps Q) (P.maps R) :=
  ⟨fun f => f.seq b,fun _ _ => rfl⟩

def Mor.plain (a : Mor P Q) : (P.maps Q).obj 0 where
  val x := ⟨fun t => (a.val x).app t.1,fun u t => (a.val x).natural u t.1⟩
  natural f h t := a.natural f h t.1

def Mor.forget (a : (P.maps Q).obj 0) : Mor P Q where
  val x := ⟨fun t => (a.val x).app (t,Arrow.drop _),
    fun u t => (a.val x).natural u (t,Arrow.drop _)⟩
  natural f h t := a.natural f h (t,Arrow.drop _)

def Mor.Monic (a : Mor P Q) := ∀ x n, Function.Injective (@(a.val x).app n)
def Mor.Local (a : Mor P Q) := ∀ x, VerticalTest (a.val x)

def Strong (R : Space W) := ∀ {P Q : Space W} (a : Mor P Q),
    a.Monic → a.Local → TrivialFibration (a.into R)

theorem Strong.fibrant (h : Strong R) : Fibrant R := by
  intro P Q a i t b
  obtain ⟨s⟩ := Pasting.TrivialFibration.contracts (h a i t)
  exact ⟨Mor.forget (s.sectionMap.app b.plain),congrArg Mor.forget (s.right b.plain)⟩

namespace Ran
variable {L T : Space V}

theorem induced_kan (k : ∀ x, KanObject (T.obj x)) (a : Mor P Q)
    (i : a.Monic) (F : Index V W) :
    KanFibration ((contramap (a.pull F) T).induce) :=
  (contramap (a.pull F) T).kan (fun x y => Pasting.Functions.kan (k x) (i (F.obj y)))

theorem induced_trivial (k : ∀ x, KanObject (T.obj x)) (a : Mor P Q)
    (i : a.Monic) (t : a.Local) (F : Index V W) :
    TrivialFibration ((contramap (a.pull F) T).induce) :=
  (contramap (a.pull F) T).trivial (fun x y =>
    Pasting.Functions.trivial (k x) (i (F.obj y)) (t (F.obj y)))

theorem strong (F : Index V W) {T : Space V} (k : ∀ x, KanObject (T.obj x)) :
    Strong (extend F T) := by
  intro P Q a i t
  refine Pasting.TrivialFibration.cancel (q := forward F P T) ?_ (adjunction F P T).one
  rw [natural_input]
  exact Pasting.TrivialFibration.seq (adjunction F Q T).trivial (induced_trivial k a i t F)

theorem fibrant (F : Index V W) {T : Space V} (k : ∀ x, KanObject (T.obj x)) :
    Fibrant (extend F T) := Strong.fibrant (strong F k)

end Ran

end Positive
end WeakUnits.Theta
