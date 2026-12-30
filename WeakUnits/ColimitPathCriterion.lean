module
public import WeakUnits.ColimitPathObstruction
public import WeakUnits.ColimitPathDegrees

@[expose] public section

/-! # The extension test for arbitrary data on the two ordinary colimits -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Attachment Bar Bar.Diagram.Base
open Pasting (Arrow Simp Map Homotopic Contraction KanObject HEquiv SimpIso)
open Pasting.Arc (atEnd)
open Pasting.Fillers (finish Acyclic Level between between_kan terminate basepoint)
open Pasting.Fillers.Moving (side)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}
namespace Term.Colimit
variable {p : Cell P} (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (full A.collected) Y).obj 0) (g : (space A.boundaryPart Y).obj 1)
    (h : ∀ j, (select Y (top A.boundaryPart)).app (e j) = atEnd g j)
    (k : SegalFibrant (system n) Y)

structure Criterion (r : Nat) : Prop where
  choices : Acyclic (transports A e g h) ∧ Acyclic (intermediate A e g h) ∧
    ∀ s : (transports A e g h).obj 0, Nonempty (Contraction (finish s))
  level : ∀ s : (transports A e g h).obj 0, KanObject (pathsInFibre s) ∧ Level r (pathsInFibre s)
  null : ∀ {s : (transports A e g h).obj 0} (c : Contraction (finish s)) b,
    Extends A e g ↔ Step.Vanishes (obstruction c b)
  loops : r = 1 → ∀ {s : (transports A e g h).obj 0} (c : Contraction (finish s)) b v,
    Extends A e g ↔ NullLoops (obstruction c b) v
  automatic : r ≠ 1 → Extends A e g
  contracts : Extends A e g → Acyclic (paths A e g)

theorem criterion {r : Nat} (z : Target (r+1) Y)
    {i : (presentations p).Obj} (u : Obstruction.Connected (presentations p).Hom i)
    (a : 1 < r → Nonempty (Contracts (presentations p))) : Criterion A e g h r := by
  have m : Acyclic (transports A e g h) := transport_choices A e g h z.fibrant
  refine ⟨⟨m,intermediates A e g h z.fibrant,fun s =>
    Pasting.TrivialFibration.contracts (Pasting.Fillers.finish_trivial m s)⟩,
    fun s => ⟨paths_kan z.fibrant s,boundary_level A g z _ _⟩,
    fun c b => extension_iff z.fibrant c b,?_,automatic A e g h u z a,
    contractible A e g h u z a⟩
  rintro rfl s c b v
  exact (extension_iff z.fibrant c b).trans
    ((null_iff (asCone (obstruction c b))).symm.trans
      (loop_test u (paths_kan z.fibrant s) (boundary_level A g z _ _) _ v))

theorem Criterion.explicit {r : Nat} (w : Criterion A e g h r) :
    ∃ s : (transports A e g h).obj 0,
    ∃ m : Map (nerve (presentations p)) (pathsInFibre s),
      (Extends A e g ↔ Step.Vanishes m) ∧
      (Extends A e g ↔ Nonempty (Contraction (terminate (paths A e g)))) ∧
      (r = 1 → ∀ v, Extends A e g ↔ NullLoops m v) ∧
      (r ≠ 1 → Extends A e g) := by
  obtain ⟨s⟩ := Acyclic.point w.choices.1
  obtain ⟨c⟩ := w.choices.2.2 s
  obtain ⟨b⟩ := Acyclic.point w.choices.2.1
  refine ⟨s,obstruction c b,w.null c b,?_,fun a => w.loops a c b,w.automatic⟩
  refine ⟨fun l => Acyclic.contraction (w.contracts l),?_⟩
  rintro ⟨d⟩
  exact (extends_iff A e g).mpr ⟨d.sectionMap.app (m := 0) ()⟩

end Term.Colimit
end
end WeakUnits.Theta.Positive.PureSite
