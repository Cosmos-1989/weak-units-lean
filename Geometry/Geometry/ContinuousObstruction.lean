module
public import Geometry.ContinuousLiftingCriterion
public import Geometry.FreeObstruction

@[expose] public section

/-! # The nullhomotopy and monodromy tests characterize lifts of the specified continuous path -/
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

abbrev restricted (A : Step p) (Y : Pre (siteCat n)) := select Y (top A.smaller)

structure ContinuousTest (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
    (g : (Theta.Site.space A.smaller Y).obj 1)
    (h : ∀ j, (restricted A Y).app (e j) = atEnd g j) (r : ℕ) : Prop
    extends Test A e g h r where
  solution : ContinuousSolution (restricted A Y) e g ↔ A.CanExtend e g
  relative : UpToHomotopy (restricted A Y) e g ↔ ContinuousSolution (restricted A Y) e g
  continuous_null : ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b,
    ContinuousSolution (restricted A Y) e g ↔ (realize (obstructionMap c b)).hom.Nullhomotopic
  continuous_loops : r = 1 → ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b v,
    ContinuousSolution (restricted A Y) e g ↔ Holonomy.ZeroAt (obstructionMap c b) v
  continuous_automatic : r ≠ 1 → ContinuousSolution (restricted A Y) e g
  resolved : ContinuousSolution (restricted A Y) e g ↔ ContractibleSpace (space (A.paths e g))

theorem continuous_test (t : Test A e g h r) (k : InjectiveFibrant Y) :
    ContinuousTest A e g h r := by
  have f : Pasting.KanFibration (restricted A Y) := select_fib k (top A.smaller)
  have a : ContinuousSolution (restricted A Y) e g ↔ A.CanExtend e g := continuous_iff f
  exact ⟨t,a,relative_iff f,fun c b => a.trans (t.null_iff c b),
    fun d {_} c b v => a.trans (t.loops d c b v),
    fun d => a.mpr (t.automatic d),a.trans t.extensions⟩

def ContinuousObstruction (p : Cell P) (Y : Pre (siteCat n)) (r : ℕ) : Prop :=
  (∃ A : Step p, ∀ q, A.old q ↔ Factor P q p) ∧
  ∀ (A : Step p) (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
    (g : (Theta.Site.space A.smaller Y).obj 1)
    (h : ∀ j, (restricted A Y).app (e j) = atEnd g j), ContinuousTest A e g h r

theorem upgrade_continuous (t : Obstruction p Y r) (k : InjectiveFibrant Y) :
    ContinuousObstruction p Y r :=
  ⟨t.1,fun _ e g h => continuous_test (t.2 _ e g h) k⟩

end Extension
end
end WeakUnits.Geometry
