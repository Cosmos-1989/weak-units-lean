module
public import WeakUnits.WalkingModel

@[expose] public section

/-! # A weak equivalence from the walking point to a terminal object of the same dimension -/

namespace WeakUnits.Cells.Native.J
open Tower (Strict)
open Tower.Coord
noncomputable section
variable {m n : Nat}

def squash (H : Globular.Model m) :
    Strict (FaceMap.ident (initial m)) H.val (singleton m).val :=
  forget H.val _ (fits m)

theorem squash_marked (H : Globular.Model m) : (squash H).Marked :=
  (Strict.marked_cells H.property (singleton m).property (squash H)).mpr
    ((terminal_resolution (initial m) m (fits m)).2.preserves (squash H))

def terminalArrow (H : Globular.Model m) : Globular.Arrow H (singleton m) :=
  Globular.Arrow.pack (u := squash H) (squash_marked H)

theorem read_terminal (H : Globular.Model m) : (terminalArrow H).read = squash H :=
  Globular.Arrow.read_pack (squash_marked H)

theorem terminal_unique (H : Globular.Model m) (p : Globular.Arrow H (singleton m)) :
    p = terminalArrow H := by
  apply Globular.Arrow.ext
  rw [read_terminal]
  exact unique H.val (FaceMap.ident (initial m)) (fits m) p.read

theorem walking_weak (m : Nat) :
    (Globular.source m).weak (a := walking m) (b := singleton m) (terminalArrow (walking m)) := by
  change (terminalArrow (walking m)).read.DK
  rw [read_terminal]
  exact (Strict.dk_cells (singleton m).property _).mpr
    ((point_filled 0 m (fits m)).dk (terminal_resolution (initial m) m (fits m)).2 _)

theorem selection_and_projection (m : Nat) (b : m ≤ 3) :
    (∀ X : Globular.Model m, ∀ p : Globular.Arrow X (singleton m), p = terminalArrow X) ∧
    (terminalArrow (walking m)).read.DK ∧
    ∀ H : Globular.Model m, ∀ x : Obj H, ∃ t : Globular.Arrow (walking m) H,
      ∀ u : Obj (walking m), (head t.read).val () u = x :=
  ⟨terminal_unique,walking_weak m,lemma_14_1_model b⟩

end
end WeakUnits.Cells.Native.J
