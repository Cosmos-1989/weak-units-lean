module
public import WeakUnits.BlockCounts

@[expose] public section

/-! # Collapsing labels of the strict three-dimensional nerve

A nondegenerate labelled presentation cannot mask any additional
degeneracy in a map into its shape. The witnesses at different levels
need not visit the same target column.
-/
namespace WeakUnits.Rewriting
open Theta Interval Stack Strict3 Collapse Collapse.Wreath Site
variable {P : Rules} {Z : Three P} {Y : Roof} {p : (strict Z).Sheet Y}

theorem space_positive :
    Nondegenerate (Support.thetaSystem 3) (spatialNerve Z) (x := Y) p ↔ p.Positive :=
  Sheet.reduced (topLength Z).directed (spaceLength Z).directed

theorem space_preserves
    (h : Nondegenerate (Support.thetaSystem 3) (spatialNerve Z) (x := Y) p) :
    Preserves (X := spatialNerve Z) (Support.thetaSystem 3) (z := Y) p := by
  have t := space_positive.mp h
  intro X f u
  change Roof at X
  change Hom X Y at f
  let c : Unit → Hom X Y := fun _ => f
  have v := single (thetaClosed 3) u
  apply (space_positive (p := p.pull f)).mpr
  refine ⟨?_,?_,?_⟩
  · intro i
    change Fin X.len at i
    obtain ⟨⟨_,j,e⟩⟩ := hit (thetaClosed 2) (Y := fun _ => Y) (p := c) v i
    erw [Label.base_edge]
    exact sheet_width t e
  · intro i k
    let D := fun j : Hits (B := fun _ => Y) c i => (Y.slot j.2.val : Stack.Board)
    have a := free_col (B := fun _ => Y) (p := c) v i
    obtain ⟨⟨⟨_,j,e⟩,l,b⟩⟩ := hit (thetaClosed 1) (X := X.slot i) (Y := D)
      (p := column (B := fun _ => Y) c i) a k
    exact sheet_height t e b
  intro i k m
  let D := fun j : Hits (B := fun _ => Y) c i => (Y.slot j.2.val : Stack.Board)
  let d : ∀ j, Hom (X.slot i : Stack.Board) (D j) := column (B := fun _ => Y) c i
  have a := free_col (B := fun _ => Y) (p := c) v i
  have b := free_col (B := D) (p := d) a k
  let H := fun l : Hits (B := D) d k => ((D l.1).slot l.2.val : OrdinalShape)
  obtain ⟨⟨⟨⟨_,j,e⟩,l,u⟩,n,w⟩⟩ := hit (thetaClosed 0)
    (X := Shape.slot (X.slot i) k) (Y := H) (p := column (B := D) d k) b m
  exact sheet_depth t e u w

theorem space_collapse {x y} {a : (spatialNerve Z).obj x} {b : (spatialNerve Z).obj y}
    (h : Nondegenerate (Support.thetaSystem 3) (spatialNerve Z) (x := Y) p)
    {r : (theta 3).hom x y} (s : Split r)
    (k : Nondegenerate (Support.thetaSystem 3) (spatialNerve Z) b)
    (f : (theta 3).hom x Y) (e : (spatialNerve Z).res f p = a) (g : (spatialNerve Z).res r b = a) :
    ∃ d, (theta 3).mul r d = f ∧ (spatialNerve Z).res d p = b :=
  same_collapse (thetaClosed 3) (space_preserves h) s k f (e.trans g.symm)

end WeakUnits.Rewriting
