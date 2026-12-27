module
public import Geometry.OneTypeDetection
public import WeakUnits.FreeObstruction

@[expose] public section

/-! # Topology of the extension fibre and independence of boundary transport -/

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

theorem vertex_of_point {X : Pasting.Simp} (x : space X) : Nonempty (X.obj 0) := by
  obtain ⟨n,s,_,_⟩ := simplex_surjective x
  exact ⟨X.act (Pasting.Arrow.pick 0) s⟩

theorem contracts_iff (w : A.Criterion e g h r) :
    A.CanExtend e g ↔ ContractibleSpace (space (A.paths e g)) := by
  refine ⟨fun u => acyclic_space (w.contracts u),fun t => ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (space (A.paths e g)))
  exact (A.canExtend_iff e g).mpr (vertex_of_point x)

theorem null_of_contraction {J : Ordinary.Category.{0,0}} {X : Pasting.Simp}
    (f : Pasting.Map (Bar.nerve J) X) (a : Bar.Contracts J) : Vanishes f := by
  refine ⟨f.app (Bar.String.const a.point 0),(a.eq.post f).trans (.of_eq ?_)⟩
  apply Pasting.Map.ext
  intro m _
  exact f.natural (Pasting.Arrow.drop m) (Bar.String.const a.point 0)

variable {s t : (A.transports e g h).obj 0}

/-- All cone choices are compared by the same continuous equivalence.
Both endpoints of each path are in the prescribed starting fibre. -/
theorem independence (k : SegalFibrant (system n) Y)
    (c : Contraction (finish s)) (d : Contraction (finish t)) :
    ∃ H : ContinuousMap.HomotopyEquiv (space (pathSpace s)) (space (pathSpace t)),
      ∀ b b', ContinuousMap.Homotopic
        (H.toFun.comp (realize (obstructionMap c b)).hom) (realize (obstructionMap d b')).hom := by
  obtain ⟨f,m,_,_,u⟩ := change_transport k c d
  refine ⟨equivalence (Pasting.KanTest.of_equiv m),fun b b' => ?_⟩
  have j := realize_homotopic (u b b')
  rw [realize_comp] at j
  exact j

theorem loop_criterion (w : A.Criterion e g h 1) (c : Contraction (finish s)) (b v) :
    A.CanExtend e g ↔ Holonomy.ZeroAt (obstructionMap c b) v :=
  ⟨fun u l => Loops.null (Holonomy.realize_null ((w.test c b).mp u)) l,
    fun u => (w.loops rfl c b v).mpr (Holonomy.null_loops (w.level s).1 u)⟩

end Extension

end
end WeakUnits.Geometry
