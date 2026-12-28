module
public import WeakUnits.PointTerminal

@[expose] public section

variable {width : Nat}

/-! # Strict selectors, their common test, and the whole unit class -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

/-- The map to a point is an equivalence for the recursive cell test. -/
theorem walking_point [UpToFour width] (d n : Nat) (e : d+n ≤ width) :
    Cellular (point d n e) ∧ Cellular (terminal (Slice.signature (directions := width) d) n e) ∧
    ∃ t : Strict (FaceMap.ident (Slice.signature (directions := width) d)) (point d n e)
        (terminal (Slice.signature (directions := width) d) n e),
      t.preservesCells ∧ t.cellDK ∧ ∀ u, u = t :=
  ⟨(cellular_iff _).mpr (resolution d n e).recursive,
    (cellular_iff _).mpr (terminal_resolution _ n e).1.recursive,projection _ _ _⟩

/-- Both quantifiers give the same condition before assuming any outer unit exists. -/
theorem strict_choices [UpToFour width] (r : Cellular U) (g : ClosedAt h U a) (e : d+1+n ≤ width)
    (q : Cells.Hom U.layer x x) :
    (∃ t : Choice e U q, passes h t) ↔ ∀ t : Choice e U q, passes h t := by
  obtain ⟨t⟩ := selector_exists e (inner_bound e) r q
  exact ⟨fun ⟨s,v⟩ u => (independence r g s u).mp v,fun z => ⟨t,z t⟩⟩

/-- A single passing choice over x determines all other passing choices there. -/
theorem unit_class [UpToFour width] (r : Cellular U) (g : ClosedAt h U a)
    {p : Cells.Hom U.layer x x} (s : Choice e U p) (v : passes h s)
    (q : Cells.Hom U.layer x x) (t : Choice e U q) :
    (passes h t ↔ UnitCell h U q) ∧ (passes h t ↔ equivalent U (bd x x) q p) := by
  have R := (cellular_iff _).mp r
  have w := (closedAt_iff a R).mpr g
  have test (u : Cells.Hom U.layer x x) (z : Choice e U u) :=
    (test_choice w R z).symm.trans
      (test_weak (N := U.system) (h := h) (x := x) (U := marks h U) w R.products (name U u))
  have b := (test p s).mp v
  have k := (test q t).trans (weak_iff h w R.products b _)
  refine ⟨k.trans (acts_iff h R q),?_⟩
  rw [← classes R]
  exact ⟨fun f => Labels.Arrays.unique h w R.products b (k.mp f),
    fun m => (test q t).mpr (change_unit h w R.products (Eq.symm m) b)⟩

end
end WeakUnits.Cells.Native.J
