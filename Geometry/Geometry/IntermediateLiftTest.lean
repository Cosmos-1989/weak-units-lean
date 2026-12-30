module
public import Geometry.PurePrincipalSquare
public import Geometry.DerivedObstructionFibre
public import Geometry.Subdivisions
public import WeakUnits.IntermediateTransport

@[expose] public section

/-! # The geometric extension test from intermediate lifts at fixed endpoints -/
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

def intermediateHomeo (A : Step p) (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
    (g : (Theta.Site.space A.smaller Y).obj 1)
    (h : ∀ j, (restricted A Y).app (e j) = atEnd g j) :
    space (A.intermediatePaths e g h) ≃ₜ space (A.choicesSpace e g h) :=
  homeo (A.pathIso e g h)

/-- All maps in the test are evaluated on the intermediate presheaf
constructed from the two simplicial replacements. -/
structure LiftTest (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
    (g : (Theta.Site.space A.smaller Y).obj 1)
    (h : ∀ j, (restricted A Y).app (e j) = atEnd g j) (r : ℕ) : Prop
    extends ContinuousTest A e g h r where
  intermediate : ContractibleSpace (space (A.intermediatePaths e g h))
  fibre : ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b,
    ∃ H : ContinuousMap.HomotopyEquiv (space (A.paths e g))
        (space (fibreOfConstants (measured c b))),
      (realize (Pasting.Fork.last _ _)).hom.comp H.toFun = (realize (valueInPaths c)).hom
  vanishes : ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b,
    Nonempty (compactLifts A e g) ↔ (realize (measured c b)).hom.Nullhomotopic
  period : r = 1 → ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b v,
    Nonempty (compactLifts A e g) ↔ Holonomy.ZeroAt (measured c b) v
  relative_fibre : Nonempty (compactLifts A e g) ↔ ContractibleSpace (pointFibre h)
  change : ∀ {s t : (A.transports e g h).obj 0}
    (c : Contraction (finish s)) (d : Contraction (finish t)),
    ∃ H : ContinuousMap.HomotopyEquiv (space (pathSpace s)) (space (pathSpace t)),
      ∀ b b', ContinuousMap.Homotopic
        (H.toFun.comp (realize (measured c b)).hom) (realize (measured d b')).hom

end Extension
end
end WeakUnits.Geometry
