module
public import Geometry.TopologicalExtensions

@[expose] public section

/-! # Contraction of the point fibre and the obstruction criterion for compact-open lifts -/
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
variable (k : SegalFibrant (system n) Y) (d : ContinuousTest A e g h r)

abbrev pointFibre (h : ∀ j, (restricted A Y).app (e j) = atEnd g j) :=
  RelativePaths.restrict (restricted A Y) e ⁻¹' {evaluationPoint h}

abbrev compactLifts (A : Step p)
    (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
    (g : (Theta.Site.space A.smaller Y).obj 1) :=
  solutions (restricted A Y) e g

theorem compact_iff : Nonempty (compactLifts A e g) ↔ ContinuousSolution (restricted A Y) e g :=
  ⟨fun ⟨q,w⟩ => ⟨q,w⟩,fun ⟨q,w⟩ => ⟨q,w⟩⟩

include d

theorem point_fibre : Nonempty (compactLifts A e g) ↔ ContractibleSpace (pointFibre h) :=
  compact_iff.trans (d.resolved.trans (solutionFibre h).contractibleSpace_iff)

theorem inhabited : Nonempty (pointFibre h) ↔ ContractibleSpace (pointFibre h) := by
  refine ⟨fun v => ?_,fun _ => inferInstance⟩
  apply (point_fibre d).mp
  exact Nonempty.map (solutionMap h ∘ (solutionFibre h).symm) v

theorem null_test {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b :
    Nonempty (compactLifts A e g) ↔ (realize (obstructionMap c b)).hom.Nullhomotopic :=
  compact_iff.trans (d.continuous_null c b)

theorem loop_test (a : r = 1) {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b v :
    Nonempty (compactLifts A e g) ↔ Holonomy.ZeroAt (obstructionMap c b) v :=
  compact_iff.trans (d.continuous_loops a c b v)

theorem automatic (a : r ≠ 1) :
    Nonempty (compactLifts A e g) ∧ ContractibleSpace (pointFibre h) :=
  let w := compact_iff.mpr (d.continuous_automatic a)
  ⟨w,(point_fibre d).mp w⟩

end Extension
end
end WeakUnits.Geometry
