module
public import WeakUnits.ShortStrips

@[expose] public section

/-! # Two elementary refinements of a three-row subdivision -/

namespace WeakUnits.Cells.Plane.Panel.Short
open Native Band Insertion
open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z p q w : Tile G}
noncomputable section

theorem merge_first (h : Vt x y p) (k : Vt y z q) (g : Vt p z w) :
    Division.le (binary g) (ternary h k g) := by
  have e := (triple_exists h k).choose_spec
  have u := (pair_exists g).choose_spec
  apply Refines.from_blocks (P := two) (Q := three) (s := pair g) (t := triple h k)
    (skipAt (0 : Fin 2)) (skip_strict _) (skip_active _)
  intro i
  change Fin 2 at i
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl
  · exact u.1.trans (block (triple h k) (i := 0) (by decide) e.1 e.2.1 h).symm
  exact u.2.trans (e.2.2.symm.trans (portion_one (triple h k) (l := 2) (by decide)).symm)

theorem merge_last (h : Vt x y p) (k : Vt y z q) (g : Vt p z w) (t : Vt x q w) :
    Division.le (binary t) (ternary h k g) := by
  have e := (triple_exists h k).choose_spec
  have u := (pair_exists t).choose_spec
  apply Refines.from_blocks (P := two) (Q := three) (s := pair t) (t := triple h k)
    (skipAt (1 : Fin 2)) (skip_strict _) (skip_active _)
  intro i
  change Fin 2 at i
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl
  · exact u.1.trans (e.1.symm.trans (portion_one (triple h k) (l := 0) (by decide)).symm)
  exact u.2.trans (block (triple h k) (i := 1) (by decide) e.2.1 e.2.2 k).symm

abbrev initialArea (d : Division w) :=
  area (boxes d.labels ⟨0,Nat.lt_trans Nat.zero_lt_one d.size⟩)

abbrev finalArea (d : Division w) :=
  area (boxes d.labels ⟨d.shape.outer.len-1,Nat.sub_lt d.shape.positive Nat.zero_lt_one⟩)

theorem binary_initial (h : Vt x y p) : initialArea (binary h) = area x :=
  congrArg area (pair_exists h).choose_spec.1

theorem ternary_initial (h : Vt x y p) (k : Vt y z q) (g : Vt p z w) :
    initialArea (ternary h k g) = area x :=
  congrArg area (triple_exists h k).choose_spec.1

theorem ternary_final (h : Vt x y p) (k : Vt y z q) (g : Vt p z w) :
    finalArea (ternary h k g) = area z :=
  congrArg area (triple_exists h k).choose_spec.2.2

end
end WeakUnits.Cells.Plane.Panel.Short
