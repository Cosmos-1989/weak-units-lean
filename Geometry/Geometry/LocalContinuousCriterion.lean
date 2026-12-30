module
public import Geometry.PointFibreObstruction
public import WeakUnits.FreeColimitObstruction

@[expose] public section

/-! # Relative lifting, compact-open paths and the fundamental group criterion on the pair -/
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

abbrev restrictToBoundary (A : Step p) (Y : Pre (siteCat n)) := select Y (top A.boundaryPart)

abbrev compactLifts (A : Step p)
    (e : Fin 2 → (Theta.Site.space (full A.collected) Y).obj 0)
    (g : (Theta.Site.space A.boundaryPart Y).obj 1) :=
  solutions (restrictToBoundary A Y) e g

abbrev pointFibre (h : ∀ j, (restrictToBoundary A Y).app (e j) = atEnd g j) :=
  RelativePaths.restrict (restrictToBoundary A Y) e ⁻¹' {evaluationPoint h}

theorem compact_iff (k : SegalFibrant (system n) Y) :
    Nonempty (compactLifts A e g) ↔ Extends A e g := by
  have v : Nonempty (compactLifts A e g) ↔ ContinuousSolution (restrictToBoundary A Y) e g :=
    ⟨fun ⟨q,w⟩ => ⟨q,w⟩,fun ⟨q,w⟩ => ⟨q,w⟩⟩
  exact v.trans (continuous_iff (select_fib k.injective (top A.boundaryPart)))

variable (w : Criterion A e g h r)
    {s : (transports A e g h).obj 0} (c : Contraction (finish s))
    (b : (intermediate A e g h).obj 0)
include w

theorem contractible_iff : Extends A e g ↔ ContractibleSpace (space (paths A e g)) := by
  refine ⟨fun u => acyclic_space (w.contracts u),fun t => ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (space (paths A e g)))
  exact (extends_iff A e g).mpr (Extension.vertex_of_point x)

theorem point_fibre (k : SegalFibrant (system n) Y) :
    Nonempty (compactLifts A e g) ↔ ContractibleSpace (pointFibre h) :=
  (compact_iff k).trans ((contractible_iff w).trans (solutionFibre h).contractibleSpace_iff)

theorem loops (z : r = 1) (v) :
    Extends A e g ↔ Holonomy.ZeroAt (obstruction c b) v :=
  ⟨fun u l => Loops.null (Holonomy.realize_null ((w.null c b).mp u)) l,
    fun u => (w.loops z c b v).mpr (Holonomy.null_loops (w.level s).1 u)⟩

theorem null_iff (u : ∃ i, Obstruction.Connected (presentations p).Hom i) :
    Extends A e g ↔ (realize (obstruction c b)).hom.Nullhomotopic := by
  refine ⟨fun v => Holonomy.realize_null ((w.null c b).mp v),fun m => ?_⟩
  by_cases z : r = 1
  · obtain ⟨i,_⟩ := u
    exact (loops w c b z (Bar.String.const i 0)).mpr (fun l => Loops.null m l)
  exact w.automatic z

end LocalExtension
end
end WeakUnits.Geometry
