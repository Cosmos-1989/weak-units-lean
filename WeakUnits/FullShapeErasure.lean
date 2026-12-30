module
public import WeakUnits.FullTerminalShape

@[expose] public section

/-! # The universal map to the unlabelled computad -/
namespace WeakUnits.Rewriting.Unmarked
open Theta Site Collapse NerveStep GlobularTest Computad Computad.HorizontalScreen
open Construction Construction.Tower
noncomputable section
variable {P P' : Rules} {Z : Three P} {Z' : Three P'}
    {C : Computad Z} {D : Computad Z'}
def box (C : Computad Z) (i : P.Box) : Box terminalEdges where
  side e := (points C).word (C.box_end i e)
  nonempty e := (points C).nonempty (C.box_end i e) (by
    rw [C.box_words]
    cases e
    · exact P.positive i
    exact P.coPositive i)
  src := @Subsingleton.elim Unit inferInstance _ _
  dst := @Subsingleton.elim Unit inferInstance _ _
  image := ()
  faces _ := @Subsingleton.elim Unit inferInstance _ _

def diagrams (C : Computad Z) : Map₂ C allShapes :=
  Map₂.ofBoxes (points C) (box C)
    (fun i e => (terminalEdges.ends (box C i) e).symm)

def pair (C : Computad Z) (i : Z.shape.Box) : Pair where
  side e := (diagrams C).grid (C.cube_end i e)
  parallel := (faces_image (diagrams C)).1 i
  full := (faces_image (diagrams C)).2 i

def eraseAll (C : Computad Z) : Map₃ C allShapes :=
  Map₃.ofCubes (diagrams C) (pair C) (fun i e => side (pair C i) e)

theorem point_unique (m k : Map₁ C allShapes) : m = k :=
  Map₁.ext (funext fun _ => rfl) (funext fun _ => rfl)

theorem diagram_unique (m k : Map₂ C allShapes) : m = k := by
  have h := point_unique m.toMap₁ k.toMap₁
  apply Map₂.ext h
  funext i
  refine box_ext (A := terminalEdges) (i := m.box i) (j := k.box i) ?_ rfl
  intro e
  exact (terminalEdges.ends _ _).symm.trans
    (((m.second.sides faces₂ i e).symm.trans
      (congrArg (fun p : Map₁ C allShapes => p.word (C.box_end i e)) h)).trans
        ((k.second.sides faces₂ i e).trans (terminalEdges.ends _ _)))

theorem erase_unique (m k : Map₃ C allShapes) : m = k := by
  have h := diagram_unique m.toMap₂ k.toMap₂
  apply Map₃.ext h
  funext i
  refine Pair.ext (i := m.cube i) (j := k.cube i) ?_
  intro e
  exact (side _ _).trans (((m.third.sides faces₃ i e).symm.trans
    (congrArg (fun p : Map₂ C allShapes => p.grid (C.cube_end i e)) h)).trans
      ((k.third.sides faces₃ i e).trans (side _ _).symm))

theorem terminal_shape (C : Computad Z) :
    ∃ u : Map₃ C allShapes, ∀ v : Map₃ C allShapes, v = u :=
  ⟨eraseAll C,fun v => erase_unique v _⟩

end
end WeakUnits.Rewriting.Unmarked
