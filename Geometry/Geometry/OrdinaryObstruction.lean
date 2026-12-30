module
public import Geometry.PointFibreObstruction

@[expose] public section

/-! # The obstruction as a continuous family of paths in the realized starting fibre -/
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
variable {s t : (A.transports e g h).obj 0} (c : Contraction (finish s))
    (b : (A.choicesSpace e g h).obj 0)

def intoOrdinary (s : (A.transports e g h).obj 0) :=
  PathRealization.evaluate ((A.initial e g h).app s) (A.endpoint e g h 0)

def ordinary := (intoOrdinary s).comp (realize (obstructionMap c b)).hom

theorem ordinary_classes (k : SegalFibrant (system n) Y) (v w) :
    (ordinary c b v).Homotopic (ordinary c b w) ↔
    Joined (realize (obstructionMap c b) v) (realize (obstructionMap c b) w) :=
  PathRealization.on_points (A.fibre_kan g k) _ _

theorem ordinary_independent (k : SegalFibrant (system n) Y) (c' : Contraction (finish s))
    (b' : (A.choicesSpace e g h).obj 0) :
    ContinuousMap.Homotopic (ordinary c b) (ordinary c' b') :=
  (ContinuousMap.Homotopic.refl (intoOrdinary s)).comp
    (realize_homotopic (obstruction_independent k c b b' c'))

theorem ordinary_null (d : ContinuousTest A e g h r) (u : Nonempty (compactLifts A e g)) :
    (ordinary c b).Nullhomotopic :=
  ((null_test d c b).mp u).comp_right (intoOrdinary s)

theorem ordinary_transport (d : ContinuousTest A e g h r) (c' : Contraction (finish t)) :
    ∃ H : ContinuousMap.HomotopyEquiv (space (pathSpace s)) (space (pathSpace t)),
      ∀ a b', ContinuousMap.Homotopic
        ((intoOrdinary t).comp (H.toFun.comp (realize (obstructionMap c a)).hom))
        (ordinary c' b') := by
  obtain ⟨H,w⟩ := d.independent c c'
  exact ⟨H, fun a b' => (ContinuousMap.Homotopic.refl _).comp (w a b')⟩

end Extension
end
end WeakUnits.Geometry
