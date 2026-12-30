module
public import Geometry.LocalExtensionTest

@[expose] public section

/-! # The ordinary pair and the relative test for every choice of local data -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Pasting (Contraction KanObject HEquiv)
open Pasting.Fillers (Acyclic finish terminate basepoint)
open Pasting.Arc (atEnd)

namespace LocalExtension
open Theta.Positive.PureSite.Term
open Theta.Positive.PureSite.Term.Colimit
variable {n r : ℕ} {P : SetPre (siteCat n)}
    {p : Cell P} {A : Step p} {Y : Pre (siteCat n)}
    {e : Fin 2 → (Theta.Site.space (full A.collected) Y).obj 0}
    {g : (Theta.Site.space A.boundaryPart Y).obj 1}
    {h : ∀ j, (select Y (top A.boundaryPart)).app (e j) = atEnd g j}
open RelativePaths
open Bar.Diagram.Base

def ObstructionOnPair (p : Cell P) (Y : Pre (siteCat n)) (r : ℕ) : Prop :=
  (∃ A : Step p, ∀ q, A.old q ↔ Factor P q p) ∧
  ∀ A : Step p, Square A ∧ ∀ (e : Fin 2 → (Theta.Site.space (full A.collected) Y).obj 0)
    (g : (Theta.Site.space A.boundaryPart Y).obj 1)
    (h : ∀ j, (restrictToBoundary A Y).app (e j) = atEnd g j), Test A e g h r

theorem upgrade (u : Cells.Native.FreeSource.LocalObstruction p Y r)
    (k : SegalFibrant (system n) Y) : ObstructionOnPair p Y r :=
  ⟨u.1,fun A => ⟨square A,fun e g h => test_of k (u.2.2 A e g h) u.2.1⟩⟩

theorem Test.explicit (w : Test A e g h r) :
    ∃ s : (transports A e g h).obj 0,
    ∃ m : Pasting.Map (Bar.nerve (presentations p)) (pathsInFibre s),
      (Nonempty (compactLifts A e g) ↔ (realize m).hom.Nullhomotopic) ∧
      (Nonempty (compactLifts A e g) ↔ ContractibleSpace (pointFibre h)) ∧
      (r = 1 → ∀ v, Nonempty (compactLifts A e g) ↔ Holonomy.ZeroAt m v) ∧
      (r ≠ 1 → Nonempty (compactLifts A e g)) := by
  obtain ⟨s⟩ := Acyclic.point w.criterion.choices.1
  obtain ⟨c⟩ := w.criterion.choices.2.2 s
  obtain ⟨b⟩ := Acyclic.point w.criterion.choices.2.1
  exact ⟨s,obstruction c b,w.null c b,w.relative,fun z => w.period z c b,w.automatic⟩

end LocalExtension
end
end WeakUnits.Geometry
