module
public import WeakUnits.IdentifyObstruction

@[expose] public section

/-! # Independence of the choices of cone and boundary transport -/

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

variable {A e g h} {s t : (A.transports e g h).obj 0}
    (c : Contraction (finish s)) (d : Contraction (finish t))
    (b b' : (A.choicesSpace e g h).obj 0)

theorem change_resolution (d : Contraction (finish s)) :
    Homotopic (inFibre c) (inFibre d) :=
  .step ((Pasting.Fillers.ResolutionPaths.change (A.initial e g h) c d
    (A.endpoint e g h 0)).pre (A.identify e g h).to)

include k

theorem obstruction_independent (d : Contraction (finish s)) :
    Homotopic (obstructionMap c b) (obstructionMap d b') :=
  ((A.independent _ k b b').post (inFibre c)).trans
    ((change_resolution c d).pre (A.atNerve (Interval.problem e g h) b'))

/-- Two transports give a uniquely determined homotopy class of
equivalences between the path spaces. It identifies the obstruction
maps for arbitrary choices of cones. -/
theorem change_transport :
    ∃ f : Map (pathSpace s) (pathSpace t), HEquiv f ∧
      Homotopic ((inFibre c).thenMap f) (inFibre d) ∧
      (∀ g, Homotopic ((inFibre c).thenMap g) (inFibre d) → Homotopic f g) ∧
      ∀ b b', Homotopic ((obstructionMap c b).thenMap f) (obstructionMap d b') := by
  obtain ⟨f,z,r,_⟩ := Pasting.Fillers.ResolutionPaths.compare (A.initial e g h) c
    (A.endpoint e g h 0) d (A.all_transports e g h k)
    (Pasting.Fillers.Moving.start_kan _ _ _ (evaluate_fib k.injective _)) (A.fibre_kan g k)
  have q : Homotopic ((inFibre c).thenMap f) (inFibre d) := r.pre (A.identify e g h).to
  refine ⟨f,z,q,?_,?_⟩
  · intro u m
    obtain ⟨i,_,a⟩ := inFibre_equiv k c
    exact (a.post f).symm.trans (((q.trans m.symm).pre i).trans (a.post u))
  intro b b'
  exact (q.pre (A.atNerve (Interval.problem e g h) b)).trans
    ((A.independent _ k b b').post (inFibre d))

variable (A e g h) in
/-- The space of transport choices is acyclic, and each transport
admits a comparison with the path space in the starting fibre. -/
theorem choices_exist :
    Acyclic (A.transports e g h) ∧ Acyclic (A.choicesSpace e g h) ∧
    ∀ s : (A.transports e g h).obj 0, Nonempty (Contraction (finish s)) :=
  ⟨A.all_transports e g h k,A.choices _ k,fun s =>
    Pasting.TrivialFibration.contracts (Pasting.Fillers.finish_trivial (A.all_transports e g h k) s)⟩

end Term.Step
end
end WeakUnits.Theta.Positive.PureSite
