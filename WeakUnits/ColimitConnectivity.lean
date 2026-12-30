module
public import WeakUnits.PairPathObstruction

@[expose] public section

/-! # The punctured category of the ordinary colimit and its contraction data -/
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

def contraction (w : Contracts (presentations p)) : Contracts A.localStage.punctured :=
  w.retract A.localIndex A.restoreIndex (by
    rw [A.local_restore]
    exact ⟨fun i => A.localStage.punctured.one i,fun f =>
      (A.localStage.punctured.right f).trans (A.localStage.punctured.left f).symm⟩)

def route {i j : (presentations p).Obj}
    (r : Obstruction.Route (presentations p).Hom i j) :
    Obstruction.Route A.localStage.punctured.Hom (A.restoreIndex.obj i)
      (A.restoreIndex.obj j) := by
  induction r with
  | start => exact .start
  | next _ f ih => exact .next ih (A.restoreIndex.map f)
  | prev _ f ih => exact .prev ih (A.restoreIndex.map f)

theorem connected {i : (presentations p).Obj}
    (u : Obstruction.Connected (presentations p).Hom i) :
    Obstruction.Connected A.localStage.punctured.Hom (A.restoreIndex.obj i) := by
  intro j
  obtain ⟨r⟩ := u (A.localIndex.obj j)
  have e : A.restoreIndex.obj (A.localIndex.obj j) = j :=
    congrArg (fun F => F.obj j) A.local_restore
  exact e ▸ (show Nonempty (Obstruction.Route A.localStage.punctured.Hom
    (A.restoreIndex.obj i) (A.restoreIndex.obj (A.localIndex.obj j))) from ⟨route A r⟩)

end Term.Colimit
end
end WeakUnits.Theta.Positive.PureSite
