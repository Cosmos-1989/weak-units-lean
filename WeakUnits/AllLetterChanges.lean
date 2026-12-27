module
public import WeakUnits.AlphabetGlobes
public import WeakUnits.TrackRepresentatives

@[expose] public section

/-! # Lifting changes over all generators at once -/

namespace WeakUnits.Cells.Plane.Comparison
open Native Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open Pasting.Arc (atEnd Joins Realizes Rel)
open PathCode Ribbon
noncomputable section
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type} {Y : Pre (siteCat 2)}

namespace Tracks
variable {Q : Choices K} {b : Scene K Y 0} (T : Tracks Q b)
    (f : ∀ w, G w → K w) (t : Subst G K)

abbrev original (b : Scene K Y 0) :=
  Globes.pair (Change.on (Subst.rename f) b) (Change.on t b)

theorem on_letter (b : Scene K Y 0) (i : Sigma G) :
    Globes.cellEnds (letters₂ G).letterGlobes
      (Globes.restricted (top (letters₂ G).core) (original f t b)) i =
        Change.endpoints b _ (f _ i.2) (t.image _ i.2) := by
  funext j
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl|rfl
  · exact ((letters₂ G).slot_at (Change.on (Subst.rename f) b) i).trans (b.congr _ _ (read_inj rfl))
  exact ((letters₂ G).slot_at (Change.on t b) i).trans (b.congr _ _ (disk_read _).symm)

theorem on_boundary (b : Scene K Y 0) (i : Sigma G) :
    (Globes.rim (letters₂ G).letterGlobes Y i).app (Globes.fixed (letters₂ G).letterGlobes
      (top (letters₂ G).core) (original f t b)) = Change.fixing b _ (f _ i.2) := by
  have h := Globes.square (letters₂ G).letterGlobes
    (Globes.restricted (top (letters₂ G).core) (original f t b) 0) i
  have r := congrFun (on_letter f t b i) 0
  exact congrArg (fun y => (space boundary Y).constant y 1)
    (h.symm.trans (congrArg (evaluate Y boundary).app r))

theorem covers_all : Globes.Covers (letters₂ G).letterGlobes (top (letters₂ G).core)
    (original f t b) (T.read f t) := by
  intro i
  rw [on_boundary,on_letter]
  exact T.covers _ _ _

theorem extends_all : Globes.Extends (letters₂ G).letterGlobes (top (letters₂ G).core)
    (original f t b) (T.read f t) := by
  intro c
  refine ⟨T.path f t c,?_,?_,?_⟩
  · intro j
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl|rfl
    · exact T.left_end f t c
    exact T.right_end f t c
  · exact Site.Label.ext fun s h => T.lower f t c s h
  exact fun i => ((letters₂ G).slot_at _ i).trans (T.reads f t c i)

def allRepresentatives : Globes.Representatives (letters₂ G).letterGlobes
    (top (letters₂ G).core) (original f t b) :=
  Globes.representativesOf _ _ _ _ (T.covers_all f t) (T.extends_all f t)

end Tracks

end
end WeakUnits.Cells.Plane.Comparison
