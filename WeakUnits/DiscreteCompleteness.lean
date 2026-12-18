module
public import WeakUnits.DiscreteRestriction
public import WeakUnits.ProductDiagrams
public import WeakUnits.CompletionGenerators
public import WeakUnits.ConnectedCores

@[expose] public section

/-! # Constant discrete complete Segal diagrams and closure under retracts -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Assembly
noncomputable section
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {E F : I → Space W} {Y : I → Pre C}
    {B : Collapses C}

open Outer (CompleteSegal Total)
open Realization
namespace Sums

abbrev disc (C : Cat) (I : Type) : Pre C := (Site.discrete C I).const

theorem all_discrete (n : Nat) (I : Type) {Z : Simp}
    (A : Boundary (restrict (site n) (disc (theta n) I)) Z) :
    Total n (disc (theta n) I) A := by
  induction n generalizing Z with
  | zero => trivial
  | succ n ih =>
    refine ⟨⟨?_,fun f _ => (Outer.one (disc (theta (n+1)) I)).sat (n := 0) f⟩,ih (Boundary.suspended (W := site n) A)⟩
    intro K L U h p
    exact ⟨fun t => p.val t (.inl ⟨t.1.val,rfl⟩),
      fun u t => p.nat u t (.inl ⟨t.1.val,rfl⟩),fun _ _ => rfl⟩

theorem discrete_complete (n : Nat) (I : Type) : CompleteSegal (disc (theta n) I) :=
  ⟨DiscreteTarget.segal (K := Site.discrete (theta n) I) (fun x => theta_constant n x I),
    all_discrete n I _⟩

theorem retract {X T : Pre (theta n)} (a : Transform X T) (b : Transform T X)
    (r : ∀ x m (z : (X.obj x).obj m), (b.val x).app ((a.val x).app z) = z)
    (k : CompleteSegal T) : CompleteSegal X := by
  obtain ⟨d,e⟩ := (Completion.characterization _).mp k
  apply (Completion.characterization X).mpr
  constructor
  · intro P Q f u v g
    obtain ⟨l,w⟩ := d f u v (g.thenMap a)
    refine ⟨l.thenMap b,Transform.ext fun x m t => ?_⟩
    exact (congrArg (fun p => (b.val x).app ((Transform.val p x).app t)) w).trans (r x m _)
  intro i g
  obtain ⟨l,w⟩ := e i (g.thenMap a)
  refine ⟨l.thenMap b,Transform.ext fun x m t => ?_⟩
  exact (congrArg (fun p => (b.val x).app ((Transform.val p x).app t)) w).trans (r x m _)

end Sums
end
end Assembly

end Positive
end WeakUnits.Theta
