module
public import WeakUnits.PureGlobeLimit

@[expose] public section

/-! # Equivalence of the homotopy limit and recursive Segal conditions -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

open Rect (Pure pure_slot)

theorem trivial_all (d : Nat) {P : Space (site d)} {Z : Simp} (B : Boundary P Z)
    (s : Rect.SpinalOn d B) (x : (theta d).Obj) :
    TrivialFibration (limit d B x).read.map := by
  induction d generalizing Z with
  | zero => exact point_trivial _
  | succ d ih =>
    exact assemble_trivial (A := B) (S := x) (fun j => limit d B.suspended (Shape.slot x j))
      (s.1 x) (fun j => ih _ s.2.2 (Shape.slot x j))

theorem trivial_pure (d : Nat) {P : Space (site d)} {Z : Simp} (B : Boundary P Z)
    (s : Rect.SpinalPure d B) (x : (theta d).Obj) (p : Pure d x) :
    TrivialFibration (limit d B x).read.map := by
  induction d generalizing Z with
  | zero => exact point_trivial _
  | succ d ih =>
    exact assemble_trivial (A := B) (S := x) (fun j => limit d B.suspended (Shape.slot x j))
      (s.1 x p) (fun j => ih _ s.2.2 (Shape.slot x j) (pure_slot p j))

theorem criterion {d : Nat} {P : Space (site d)} (k : Fibrant P) :
    Segal P ↔ Rect.SpinalOn d (Ran.ground P) := by
  constructor
  · intro h
    exact (on_all d _ (ground k) (fun x _ =>
      (coherent_iff d (Ran.ground P) k x).mp (h x))).1
  intro s x
  exact (coherent_iff d (Ran.ground P) k x).mpr (.of_trivial (trivial_all d _ s x))

theorem pure_criterion {d : Nat} {Y : Space (PureSite.arrows d)} (k : Fibrant Y) :
    PureSegal Y ↔ PureSite.Spinal Y := by
  have l : Fibrant (Subsite.extend Y) := Subsite.extend_fibrant k
  constructor
  · intro h
    refine (on_pure d _ (Joint.mono (ground l) (fun _ _ => trivial)) ?_).1
    intro x p
    exact (coherent_iff d (Ran.ground _) l x).mp (Faces.to_all h x p)
  intro s
  apply Faces.from_all
  intro x p
  exact (coherent_iff d (Ran.ground _) l x).mpr (.of_trivial (trivial_pure d _ s x p))

end Globes
end
end WeakUnits.Theta.Positive
