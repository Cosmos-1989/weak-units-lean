module
public import WeakUnits.ObstructionChoices

@[expose] public section

/-! # The full loop test inside the specified starting fibre -/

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

def CanExtend (A : Step p) (e : Fin 2 → (space (full A.larger) Y).obj 0)
    (g : (space A.smaller Y).obj 1) :=
  ∃ v, (∀ j, atEnd v j = e j) ∧ (select Y (top A.smaller)).app v = g

theorem canExtend_iff (A : Step p) (e : Fin 2 → (space (full A.larger) Y).obj 0)
    (g : (space A.smaller Y).obj 1) :
    A.CanExtend e g ↔ Nonempty ((A.paths e g).obj 0) := by
  constructor
  · rintro ⟨_,l,r⟩
    exact Interval.from_edge l r
  rintro ⟨t⟩
  exact Indexed.edge t

def Vanishes {K L : Simp} (m : Map K L) :=
  ∃ z, Homotopic m ((terminate _).thenMap (basepoint z))

theorem vanishes_iff {K L M : Simp} (m : Map K L) {f : Map L M} (h : HEquiv f) :
    Vanishes (m.thenMap f) ↔ Vanishes m := by
  obtain ⟨i,l,_⟩ := h
  constructor
  · rintro ⟨z,r⟩
    exact ⟨i.app z,(l.pre m).symm.trans ((r.post i).trans
      (.of_eq (Map.ext fun _ => i.natural _ z)))⟩
  rintro ⟨z,r⟩
  exact ⟨f.app z,(r.post f).trans (.of_eq (Map.ext fun _ => f.natural _ z))⟩

include k in
theorem extension_iff : A.CanExtend e g ↔ Vanishes (obstructionMap c b) :=
  ((A.path_criterion e g h k).2 b).trans
    (vanishes_iff _ (inFibre_equiv k c)).symm

variable {i : (Term.presentations p).Obj} (u : Obstruction.Connected (Term.presentations p).Hom i)

include u

/-- Degree two. The loop criterion is evaluated on the transported
map itself, at any vertex of the punctured presentation nerve. -/
theorem loop_iff (z : Target 2 Y) (v : (nerve (Term.presentations p)).obj 0) :
    A.CanExtend e g ↔ NullLoops (obstructionMap c b) v := by
  have d : OneType (pathSpace s) := A.starting_fibre g z _ _
  exact (extension_iff z.fibrant c b).trans
    ((null_iff (asCone (obstructionMap c b))).symm.trans
      (loop_test u (pathSpace_kan z.fibrant s) d _ v))

theorem loops_contract (z : Target 2 Y) (v : (nerve (Term.presentations p)).obj 0) :
    Nonempty (Contraction (terminate (A.paths e g))) ↔ NullLoops (obstructionMap c b) v := by
  rw [← loop_iff c b u z v,canExtend_iff]
  refine ⟨fun ⟨a⟩ => ⟨a.sectionMap.app (m := 0) ()⟩,fun w => ?_⟩
  exact Pasting.Fillers.Acyclic.contraction (A.contractible_if_exists e g h u z w)

end Term.Step
end
end WeakUnits.Theta.Positive.PureSite
