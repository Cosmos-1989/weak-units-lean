module
public import WeakUnits.TableDichotomy
public import WeakUnits.SlidingHomotopy

@[expose] public section

/-! # Substitution acts on each consecutive interval of a vertical string -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
def replace (f : Subst G K) (a : StringOf x) : StringOf (f.act x) where
  len := a.len
  long := a.long
  rows := {
    get := fun p q => f.act (a.rows.get p q)
    split := fun p q v => f.products (a.rows.split p q v) }
  total := congrArg f.act a.total

theorem compatible (f : Subst G K) {a b : StringOf x} (h : ColumnRefines a b) :
    ColumnRefines (replace f a) (replace f b) := by
  obtain ⟨u,h⟩ := h
  exact ⟨u,fun i => congrArg f.act (h i)⟩

theorem line_replace (f : Subst G K) (a : Division x) :
    line (a.mappedBy f) = replace f (line a) := by
  have h : verticalBlocks a.shape (f.strip a.labels) = (replace f (line a)).rows :=
    Blocks.ext fun _ => f.on_portion a.labels _ _
  unfold line replace
  change verticalBlocks a.shape (f.strip a.labels) = _ at h
  cases a
  simp only [Division.mappedBy] at *
  exact StringOf.mk.injEq .. |>.mpr ⟨rfl,heq_of_eq h⟩

def asDivision (a : StringOf x) : Division x := (line_onto a).choose

theorem roundtrip (a : StringOf x) : line (asDivision a) = a :=
  (line_onto a).choose_spec

theorem asDivision_refines {a b : StringOf x} (h : ColumnRefines a b) :
    Division.le (asDivision a) (asDivision b) := by
  rw [← line_refines,roundtrip,roundtrip]
  exact h

end
end WeakUnits.Cells.Plane.Tiling
