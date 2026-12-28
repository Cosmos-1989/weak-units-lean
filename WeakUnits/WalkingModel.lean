module
public import WeakUnits.StrictSelectorCriterion
public import WeakUnits.FiniteTowerCategory

@[expose] public section

/-! # Point selection as a morphism of the relative category in each native dimension -/

namespace WeakUnits.Cells.Native.J
open Tower (Strict)
open Tower.Coord
noncomputable section
variable {m n : Nat}

theorem fits (m : Nat) : 0 + m ≤ m := Nat.le_of_eq (Nat.zero_add m)

/-- The walking point as an actual object of the relative category in
dimension m, with direction set Fin m and its single initial wall. -/
def walking (m : Nat) : Globular.Model m :=
  ⟨point 0 m (fits m),(resolution 0 m (fits m)).recursive⟩

def singleton (m : Nat) : Globular.Model m :=
  ⟨terminal (initial m) m (fits m),(terminal_resolution _ m (fits m)).1.recursive⟩

theorem sole (m : Nat) : ∃ u : (walking m).val.layer.X (), ∀ v, u = v :=
  point_object 0 m (fits m)

abbrev Obj (H : Globular.Model m) := H.val.layer.X ()

def select (b : m ≤ 3) (H : Globular.Model m) (x : Obj H) :
    Globular.Arrow (walking m) H :=
  let t := choose (fits m) b H.property x
  Globular.Arrow.pack (u := t.map) t.marked

theorem selects (b : m ≤ 3) (H : Globular.Model m) (x : Obj H) (u : Obj (walking m)) :
    (head (select b H x).read).val () u = x := by
  unfold select
  dsimp only
  erw [Globular.Arrow.read_pack (X := walking m) (Y := H)
    (u := (choose (fits m) b H.property x).map) (choose (fits m) b H.property x).marked]
  exact (choose (fits m) b H.property x).picks u

/-- Lemma 14.1 in the relative category of Definition 7.1. -/
theorem lemma_14_1_model (b : m ≤ 3) (H : Globular.Model m) (x : Obj H) :
    ∃ t : Globular.Arrow (walking m) H, ∀ u, (head t.read).val () u = x :=
  ⟨select b H x,selects b H x⟩

theorem split_evaluation (b : m ≤ 3) (H : Globular.Model m) (u : Obj (walking m)) :
    Function.RightInverse (select b H)
      (fun t : Globular.Arrow (walking m) H => (head t.read).val () u) :=
  fun x => selects b H x u

end
end WeakUnits.Cells.Native.J
