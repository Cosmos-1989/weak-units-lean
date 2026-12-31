module
public import WeakUnits.LowerGlobes
public import WeakUnits.ThetaLineEquivalence
public import WeakUnits.ThetaAxisTests

@[expose] public section

/-! # Restriction to the horizontal simplex category preserves injective Segal fibrancy -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
abbrev horizontalLine (C : Cat) : Reduction (wreath C) (theta 1) := (Reduction.terminal C).slots
abbrev line (X : Pre (wreath C)) : Pre (theta 1) := X.pull (horizontalLine C).i

theorem last_active (n : Nat) (x : (theta n).Obj) :
    (thetaSystem n).active ((theta n).last x) := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨⟨rfl,rfl⟩,fun _ j => Fin.elim0 j⟩

theorem terminal_globe (n : Nat) : (thetaSystem n).globe (theta n).pt := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨Nat.zero_le _,fun j => Fin.elim0 j⟩

theorem horizontal_image (n : Nat) {x : (theta (n+1)).Obj} {y : (theta 1).Obj}
    (f : (theta 1).hom ((horizontalLine (theta n)).r.obj x) y) :
    (thetaSystem (n+1)).image ((horizontalLine (theta n)).toHigher f) =
      (horizontalLine (theta n)).i.obj ((thetaSystem 1).image f) := by
  let H : Reduction (theta (n+1)) (theta 1) := horizontalLine (theta n)
  let S := thetaSystem 1
  obtain ⟨g,k,t⟩ := S.spec f
  have e : (theta (n+1)).mul (H.toHigher (S.principal f)) (H.i.map (S.embed f)) =
      H.toHigher f := by
    rw [← H.higher ((theta (n+1)).mul _ _),H.target,H.lower,t]
  have u : (thetaSystem (n+1)).active (H.toHigher (S.principal f)) :=
    ⟨g.1,fun _ _ _ => last_active _ _⟩
  have v : (thetaSystem (n+1)).inert (H.i.map (S.embed f)) :=
    ⟨k.1,fun _ _ _ => (thetaSystem n).inert_id _⟩
  have a := ((thetaSystem (n+1)).image_factor u v).1
  rw [e] at a
  exact a

end
end WeakUnits.Theta.Positive.Outer.Axes
