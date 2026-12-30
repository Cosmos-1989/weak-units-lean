module
public import Geometry.LocalContinuousCriterion
public import Geometry.LocalDerivedFibre
public import Geometry.OrdinaryColimitSquare

@[expose] public section

/-! # The obstruction on the ordinary pair, independent of the choice of ambient stage -/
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

structure Test (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (Theta.Site.space (full A.collected) Y).obj 0)
    (g : (Theta.Site.space A.boundaryPart Y).obj 1)
    (h : ∀ j, (restrictToBoundary A Y).app (e j) = atEnd g j) (r : ℕ) : Prop where
  criterion : Criterion A e g h r
  transport : ContractibleSpace (space (transports A e g h))
  choices : ContractibleSpace (space (intermediate A e g h))
  change : ∀ {s t : (transports A e g h).obj 0}
    (c : Contraction (finish s)) (d : Contraction (finish t)),
    ∃ H : ContinuousMap.HomotopyEquiv (space (pathsInFibre s)) (space (pathsInFibre t)),
      ∀ u v, ContinuousMap.Homotopic
        (H.toFun.comp (realize (obstruction c u)).hom) (realize (obstruction d v)).hom
  fibre : ∀ {s : (transports A e g h).obj 0} (c : Contraction (finish s)) b,
    ∃ H : ContinuousMap.HomotopyEquiv (space (paths A e g))
        (space (fibreOfConstants (obstruction c b))),
      (realize (Pasting.Fork.last _ _)).hom.comp H.toFun = (realize (value c)).hom
  solution : Nonempty (compactLifts A e g) ↔ Extends A e g
  null : ∀ {s : (transports A e g h).obj 0} (c : Contraction (finish s)) b,
    Nonempty (compactLifts A e g) ↔ (realize (obstruction c b)).hom.Nullhomotopic
  period : r = 1 → ∀ {s : (transports A e g h).obj 0} (c : Contraction (finish s)) b v,
    Nonempty (compactLifts A e g) ↔ Holonomy.ZeroAt (obstruction c b) v
  automatic : r ≠ 1 → Nonempty (compactLifts A e g)
  relative : Nonempty (compactLifts A e g) ↔ ContractibleSpace (pointFibre h)

theorem test_of (k : SegalFibrant (system n) Y) (w : Criterion A e g h r)
    (u : ∃ i, Obstruction.Connected (presentations p).Hom i) : Test A e g h r :=
  ⟨w,acyclic_space w.choices.1,acyclic_space w.choices.2.1,
    fun c d => independence k c d,fun c b => realized_fibre k c b,compact_iff k,
    fun c b => (compact_iff k).trans (LocalExtension.null_iff w c b u),
    fun z {_} c b v => (compact_iff k).trans (loops w c b z v),
    fun z => (compact_iff k).mpr (w.automatic z),point_fibre w k⟩

end LocalExtension
end
end WeakUnits.Geometry
