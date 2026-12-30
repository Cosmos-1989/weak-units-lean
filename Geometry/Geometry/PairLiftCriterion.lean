module
public import Geometry.LiftObstruction
public import Geometry.PureLocalSquare
public import Geometry.PurePartColimit
public import Geometry.DerivedObstructionFibre

@[expose] public section

/-! # Computing the relative obstruction on the colimit pair by excision -/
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

def pairHomeo (A : Step p) (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
    (g : (Theta.Site.space A.smaller Y).obj 1)
    (h : ∀ j, (restricted A Y).app (e j) = atEnd g j) :
    space (A.intermediatePaths e g h) ≃ₜ space (A.localPaths e g h) :=
  homeo (A.pathComparison e g h)

variable (w : LiftTest A e g h r) {s t : (A.transports e g h).obj 0}
    (c : Contraction (finish s)) (v : (A.localPaths e g h).obj 0)

namespace LiftTest
include w

theorem on_colimit : ContractibleSpace (space (A.localPaths e g h)) :=
  (pairHomeo A e g h).contractibleSpace_iff.mp w.intermediate

theorem pair_fibre :
    ∃ H : ContinuousMap.HomotopyEquiv (space (A.paths e g))
        (space (fibreOfConstants (onPair c v))),
      (realize (Pasting.Fork.last _ _)).hom.comp H.toFun = (realize (valueInPaths c)).hom := by
  rw [onPair_eq]
  exact w.fibre c _

theorem pair_vanishes :
    Nonempty (compactLifts A e g) ↔ (realize (onPair c v)).hom.Nullhomotopic := by
  rw [onPair_eq]
  exact w.vanishes c _

theorem pair_period (z : r = 1) (x) :
    Nonempty (compactLifts A e g) ↔ Holonomy.ZeroAt (onPair c v) x := by
  rw [onPair_eq]
  exact w.period z c _ x

theorem pair_change (d : Contraction (finish t)) :
    ∃ H : ContinuousMap.HomotopyEquiv (space (pathSpace s)) (space (pathSpace t)),
      ∀ a b, ContinuousMap.Homotopic
        (H.toFun.comp (realize (onPair c a)).hom) (realize (onPair d b)).hom := by
  obtain ⟨H,m⟩ := w.change c d
  refine ⟨H,fun a b => ?_⟩
  rw [onPair_eq,onPair_eq]
  exact m _ _

end LiftTest

end Extension
end
end WeakUnits.Geometry
