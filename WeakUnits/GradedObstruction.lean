module
public import WeakUnits.TransportPresentations
public import WeakUnits.FreeColimitObstruction

@[expose] public section

/-! # The obstruction on the minimal factor pair and on every larger admissible pair -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Ordinary Bar
noncomputable section
variable {n : Nat} {P Q : SetPre (siteCat n)}
    {J K : Category.{0,0}} {p : Cell P} {q : Cell Q}

open Cells.Native.FreeSource
namespace PresentationData
variable {G : Cell P → Prop} {Y : Pre (siteCat n)} {r : Nat}

theorem obstruction (w : PresentationData G) (p : Cell P) (h : ¬ G p)
    (k : PureSite.Target (r+1) Y) (a : 1 < r → n = 1) :
    ObstructionAt p Y r ∧ LocalObstruction p Y r := by
  have m : ∃ A : Step p, ∀ q, A.old q ↔ Factor P q p :=
    ⟨w.grade.minimal p,w.grade.minimal_old p⟩
  obtain ⟨i,d⟩ := w.connected p h
  have c : 1 < r → Nonempty (Contracts (presentations p)) := fun g => w.paths (a g) p h
  exact ⟨⟨m,fun A e g v => A.criterion_of_index e g v k d c⟩,
    m,⟨i,d⟩,fun A e g v => Colimit.criterion A e g v k d c⟩

/-- Proper factors are exactly the required predecessors. Every closed
family that contains these direct predecessors contains their closure. -/
theorem least (w : PresentationData G) (p : Cell P) (A : Step p) :
    ∀ q, (w.grade.minimal p).old q → A.old q := by
  intro q h
  have g := (w.grade.minimal_old p q).mp h
  cases g with
  | single e => exact A.ready e
  | tail b e => exact A.closed.down b (A.ready e)

end PresentationData

end
end WeakUnits.Theta.Positive.PureSite.Term
