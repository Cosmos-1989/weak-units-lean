module
public import WeakUnits.ColimitBoundaryPaths
public import WeakUnits.ColimitConnectivity

@[expose] public section

/-! # The actual nerve map and the extension criterion before transport -/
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

abbrev atGlobe : Map (paths A e g) (lifts A e g h) :=
  (Interval.problem e g h).localize A.tip

variable {A e g h} (b : (intermediate A e g h).obj 0)
open Stage.Intermediate

def onNerve : Map (nerve (presentations p)) (lifts A e g h) :=
  A.localNerve.inv.thenMap (Stage.Intermediate.obstruction b)

theorem value {m : Nat} (q : Bar.String (presentations p) m)
    (t : (Pasting.simplex 1).obj m) :
    Problem.read ((onNerve b).app q) t (Arrow.ident _) =
      valueAt b t (Arrow.drop _)
        (chart A.localStage ((siteCat n).unit (peak n)) (q.post A.restoreIndex)) :=
  obstruction_value b _ t

include k
theorem independent (b' : (intermediate A e g h).obj 0) :
    Homotopic (onNerve b) (onNerve b') := by
  let d := Interval.problem e g h
  have j := congrArg (A.localStage.based d).projMap.onLimit.components
    (unique_component (Stage.cone_acyclic A.local_proper k d)
      ((unpack A.localStage d).app b) ((unpack A.localStage d).app b'))
  exact (map_path j).pre _

theorem test : Extends A e g ↔ Step.Vanishes (onNerve b) := by
  let t := Stage.Intermediate.obstruction b
  refine (Interval.edge_iff e g h).trans ((Stage.obstruction_iff A.local_proper k
    ((unpack A.localStage (Interval.problem e g h)).app b)).trans ?_)
  refine ⟨fun ⟨z,H⟩ => ⟨z,H.pre A.localNerve.inv⟩,?_⟩
  rintro ⟨z,H⟩
  have eq : A.localNerve.to.thenMap (onNerve b) = t :=
    Map.ext fun u => congrArg t.app (A.localNerve.left u)
  exact ⟨z,(Homotopic.of_eq eq.symm).trans (H.pre A.localNerve.to)⟩

end Term.Colimit
end
end WeakUnits.Theta.Positive.PureSite
