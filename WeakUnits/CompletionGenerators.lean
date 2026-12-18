module
public import WeakUnits.SaturationGenerators
public import WeakUnits.InverseGenerators

@[expose] public section

/-! # Small generating tests for complete Segal diagrams on every Θₙ -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

namespace Completion
open Entire SmallObject
open Outer
open Disks (pair)

abbrev Keys (n : Nat) := (theta n).Obj × Nat ⊕ (Fin n × Nat) ⊕ GlobeInverse.Codes n

def saturated (i : Fin n) (m : Nat) :=
  Saturation.test (pair n i).down ((pair n i).faces.face false) m

def tests (n : Nat) : Keys n → Test (theta n)
  | .inl (x,m) => Core.test (Support.thetaSystem n) x m
  | .inr (.inl (i,m)) => saturated i m
  | .inr (.inr P) => GlobeInverse.test P

theorem valid (k : CompleteSegal T) (i : Keys n) : TrivialFibration ((tests n i).inc.into T) := by
  rcases i with ⟨x,m⟩|⟨i,m⟩|P
  · exact Core.valid _ k.fibrant _ _
  · exact Saturation.valid ((pair n i).split false) k.fibrant.injective (k.complete.tests i) m
  exact GlobeInverse.valid k P

theorem criterion (k : InjectiveFibrant T) (l : ∀ i, Extends (tests n i).inc T) : CompleteSegal T := by
  have g := Core.criterion (Support.thetaSystem n) k (fun x m => l (.inl (x,m)))
  have s : Disks.Complete T := fun i => Saturation.criterion ((pair n i).split false) k
    (fun m => l (.inr (.inl (i,m))))
  exact ⟨g,GlobeInverse.total s (GlobeInverse.criterion (Boundary.good g (site n))
    (fun P => l (.inr (.inr P))))⟩

theorem characterization (T : Pre (theta n)) : CompleteSegal T ↔
    InjectiveFibrant T ∧ ∀ i, Extends (tests n i).inc T := by
  refine ⟨fun k => ⟨k.fibrant.injective,?_⟩,fun h => criterion h.1 h.2⟩
  intro i f
  obtain ⟨s⟩ := Pasting.TrivialFibration.contracts (valid k i)
  exact ⟨Transform.forget (s.sectionMap.app f.plain),congrArg Transform.forget (s.right f.plain)⟩

end Completion
end
end Realization
end Positive
end WeakUnits.Theta
