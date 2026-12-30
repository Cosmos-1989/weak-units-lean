module
public import Geometry.IntermediateLiftCriterion

@[expose] public section

/-! # The relative homotopy pushout and path criterion for all choices of the old part -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Pasting (Contraction KanObject HEquiv)
open Pasting.Fillers (Acyclic finish terminate basepoint)
open Pasting.Arc (atEnd)

namespace Extension
open Theta.Positive.PureSite.Term
open Theta.Positive.PureSite.Term.Step
variable {n r : ℕ} {P : SetPre (siteCat n)}
    {p : Cell P} {A : Step p} {Y : Pre (siteCat n)}
    {e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0}
    {g : (Theta.Site.space A.smaller Y).obj 1}
    {h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j}
open RelativePaths
open Bar.Diagram.Base

def LiftObstruction (p : Cell P) (Y : Pre (siteCat n)) (r : ℕ) : Prop :=
  (∃ A : Step p, ∀ q, A.old q ↔ Factor P q p) ∧
  ∀ A : Step p, RelativeSquare A ∧
    ∀ (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
      (g : (Theta.Site.space A.smaller Y).obj 1)
      (h : ∀ j, (restricted A Y).app (e j) = atEnd g j), LiftTest A e g h r

theorem upgrade_lifts (t : ContinuousObstruction p Y r) (k : SegalFibrant (system n) Y) :
    LiftObstruction p Y r :=
  ⟨t.1,fun A => ⟨relative_square A,fun e g h => lift_test (t.2 A e g h) k⟩⟩

theorem LiftObstruction.intrinsic (t : LiftObstruction p Y r) :
    ContinuousObstruction p Y r :=
  ⟨t.1,fun A e g h => ((t.2 A).2 e g h).toContinuousTest⟩

end Extension
end
end WeakUnits.Geometry
