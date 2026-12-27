module
public import WeakUnits.TransportedLoops

@[expose] public section

/-! # Vanishing, automatic extension and contraction on a fixed proper part -/

namespace WeakUnits.Theta.Positive.PureSite
open Site Attachment Bar Bar.Diagram.Base
open Pasting (Arrow Simp Map Homotopic Contraction KanObject HEquiv SimpIso)
open Pasting.Arc (atEnd fibre)
open Pasting.Fillers (Acyclic Level between between_kan finish terminate basepoint)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}

namespace Term.Step
variable {p : Cell P} (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (full A.larger) Y).obj 0) (g : (space A.smaller Y).obj 1)
    (h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j)
    (k : SegalFibrant (system n) Y)

/-- The obstruction at a term with a prescribed comparison on its
proper part. The truncation index is the one for the path space,
one below that of the starting fibre. -/
structure Criterion (r : Nat) : Prop where
  choices : Acyclic (A.transports e g h) ∧ Acyclic (A.choicesSpace e g h) ∧
    ∀ s : (A.transports e g h).obj 0, Nonempty (Contraction (finish s))
  level : ∀ s : (A.transports e g h).obj 0, KanObject (pathSpace s) ∧ Level r (pathSpace s)
  test : ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b,
    A.CanExtend e g ↔ Vanishes (obstructionMap c b)
  loops : r = 1 → ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b v,
    A.CanExtend e g ↔ NullLoops (obstructionMap c b) v
  automatic : r = 0 → A.CanExtend e g
  contracts : A.CanExtend e g → Acyclic (A.paths e g)

variable {A e g h} {r : Nat}

theorem Criterion.explicit (w : A.Criterion e g h r) :
    ∃ s : (A.transports e g h).obj 0,
    ∃ m : Map (nerve (Term.presentations p)) (pathSpace s),
      (A.CanExtend e g ↔ Vanishes m) ∧
      (A.CanExtend e g ↔ Nonempty (Contraction (terminate (A.paths e g)))) ∧
      (r = 1 → ∀ v, A.CanExtend e g ↔ NullLoops m v) ∧
      (r = 0 → A.CanExtend e g) := by
  obtain ⟨s⟩ := Acyclic.point w.choices.1
  obtain ⟨c⟩ := w.choices.2.2 s
  obtain ⟨b⟩ := Acyclic.point w.choices.2.1
  refine ⟨s,obstructionMap c b,w.test c b,?_,fun a => w.loops a c b,w.automatic⟩
  refine ⟨fun l => Acyclic.contraction (w.contracts l),?_⟩
  rintro ⟨d⟩
  exact (A.canExtend_iff e g).mpr ⟨d.sectionMap.app (m := 0) ()⟩

variable (A e g h)

theorem criterion_of_index (z : Target (r+1) Y)
    {i : (Term.presentations p).Obj} (u : Obstruction.Connected (Term.presentations p).Hom i)
    (a : 1 < r → Nonempty (Contracts (Term.presentations p))) : A.Criterion e g h r := by
  refine ⟨A.choices_exist e g h z.fibrant,
    fun s => ⟨pathSpace_kan z.fibrant s,A.starting_fibre g z _ _⟩,
    fun c b => extension_iff z.fibrant c b,?_,?_,?_⟩
  · rintro rfl _ c b v
    exact loop_iff c b u z v
  · rintro rfl
    exact (A.canExtend_iff e g).mpr (Acyclic.point (A.automatic e g h u z))
  intro j
  by_cases l : 1 < r
  · exact A.path_contraction e g h z.fibrant (Classical.choice (a l))
  have d : r = 0 ∨ r = 1 := by omega
  rcases d with rfl | rfl
  · exact A.automatic e g h u z
  exact A.contractible_if_exists e g h u z ((A.canExtend_iff e g).mp j)

end Term.Step
end
end WeakUnits.Theta.Positive.PureSite
