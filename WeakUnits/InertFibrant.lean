module
public import WeakUnits.InertRestriction

@[expose] public section

/-! # Restriction of injective lifting to pure inert maps -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {S : Support C} {U : Subsite W} (r : Closed S U)
    {P Q : Space (faces U S).arrows} {X : Pre (allowed U)}

def spreadMap (a : Mor P Q) : Mor (spread r P) (spread r Q) where
  val := fun
    | none => Pasting.identity _
    | some x => a.val x
  natural := by
    intro x y n f k t
    cases y with
    | none => cases t
    | some y =>
      cases x with
      | none => cases f
      | some x => exact a.natural f.val k t

def spreadTo (a : Mor P (pullFaces r X)) : Mor (spread r P) (restrict (inside (system r)) X) where
  val := fun
    | none => ⟨fun t => Empty.elim t,fun _ t => Empty.elim t⟩
    | some x => a.val x
  natural := by
    intro x y n f k t
    cases y with
    | none => cases t
    | some y =>
      cases x with
      | none => cases f
      | some x => exact a.natural f.val k t

theorem void_test (f : Map (Pasting.discrete Empty) (Pasting.discrete Empty)) : VerticalTest f :=
  fun _ _ => ⟨fun t => Empty.elim t.1,fun _ t => Empty.elim t.1,fun t => Empty.elim t.1⟩

theorem pull_fibrant (k : InjectiveFibrant X) : Fibrant (pullFaces r X) := by
  intro P Q a i t b
  have mono : (spreadMap r a).Monic := by
    intro x
    cases x with
    | none => exact fun _ y => Empty.elim y
    | some x => exact i x
  have test : (spreadMap r a).Local := by
    intro x
    cases x with
    | none => exact void_test _
    | some x => exact t x
  obtain ⟨d,h⟩ := faces_fibrant (system r) k (spreadMap r a) mono test (spreadTo r b)
  refine ⟨⟨fun x => d.val (coord U x),fun f p => d.natural (leg U f (r.embed _ p)) p⟩,?_⟩
  exact Mor.ext fun x m t => congrArg (fun g : Mor (spread r P) (restrict (inside (system r)) X) =>
    (Mor.val g (coord U x)).app (m := m) t) h

end Augmented
end
end WeakUnits.Theta.Positive
