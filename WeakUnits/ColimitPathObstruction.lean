module
public import WeakUnits.ColimitNerveMap
public import WeakUnits.ColimitTransport

@[expose] public section

/-! # Extensions on the colimit as the homotopy fibre of the constant-map inclusion -/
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

variable {A e g h} {s t : (transports A e g h).obj 0}
    (c : Contraction (finish s)) (b : (intermediate A e g h).obj 0)

def obstruction := (onNerve b).thenMap (carry c)

include k
theorem extension_fibre :
    ∃ u : Map (paths A e g) (fibreOfConstants (obstruction c b)),
      HEquiv u ∧ u.thenMap (Pasting.Fork.last _ _) = (atGlobe A e g h).thenMap (carry c) :=
  A.localStage.change_fibre (Interval.problem e g h)
    ((Stage.Intermediate.unpack A.localStage _).app b) A.local_proper k
    A.localNerve.inv (carry c) (paths_kan k s)
    (HEquiv.of_iso A.localNerve.symm) (carry_equiv k c)

theorem extension_iff : Extends A e g ↔ Step.Vanishes (obstruction c b) :=
  (test k b).trans (Step.vanishes_iff _ (carry_equiv k c)).symm

theorem change_transport (d : Contraction (finish t)) :
    ∃ f : Map (pathsInFibre s) (pathsInFibre t), HEquiv f ∧
      Homotopic ((carry c).thenMap f) (carry d) ∧
      (∀ g, Homotopic ((carry c).thenMap g) (carry d) → Homotopic f g) ∧
      ∀ u v, Homotopic ((obstruction c u).thenMap f) (obstruction d v) := by
  obtain ⟨f,z,r,_⟩ := Pasting.Fillers.ResolutionPaths.compare (initial A e g h) c
    (endpoint A e g h 0) d (transport_choices A e g h k)
    (Pasting.Fillers.Moving.start_kan _ _ _ (evaluate_fib k.injective _)) (start_kan A g k)
  have q : Homotopic ((carry c).thenMap f) (carry d) := r.pre (identify A e g h).to
  refine ⟨f,z,q,?_,?_⟩
  · intro u m
    obtain ⟨i,_,a⟩ := carry_equiv k c
    exact (a.post f).symm.trans (((q.trans m.symm).pre i).trans (a.post u))
  intro u v
  exact (q.pre (onNerve u)).trans ((independent k u v).post (carry d))

end Term.Colimit
end
end WeakUnits.Theta.Positive.PureSite
