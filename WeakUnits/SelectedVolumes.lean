module
public import WeakUnits.VolumeCoordinates

@[expose] public section

/-! # Generating the three-cells under precisely the three same-dimensional products -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

/-- A volume is atomic only at a generating globe, with the fixed
selected diagrams as its actual two faces. -/
def atomic (a : D.Shell) (p : D.volumes.vertices.X a) : Prop :=
  ∃ j : Z.shape.Box, D.volume p = D.include₃.app (x := disk₃) (C.letter₃ j)

noncomputable def changes : Choice D.volumes.vertices := Choice.generated D.atomic

noncomputable def change {a : D.Shell} (p : D.changes.X a) := D.volume (a := a) p.val

theorem change_injective (a) : Function.Injective (D.change (a := a)) :=
  fun _ _ e => Subtype.ext (D.volume_injective _ e)

theorem change_face {a} (p : D.changes.X a) (e) :
    D.nerve.res (faces₃.face e) (D.change p) = D.include₂.app (x := disk₂) (D.edgeGrid a e).grid :=
  D.volume_face p.val e

theorem admits (a : D.Shell) (j : Z.shape.Box)
    (h : ∀ e, C.cube_end j e = (D.edgeGrid a e).grid) :
    ∃ p : D.changes.X a, D.change p = D.include₃.app (x := disk₃) (C.letter₃ j) := by
  have k (e) : D.nerve.res (faces₃.face e) (D.include₃.app (x := disk₃) (C.letter₃ j)) =
      D.include₂.app (x := disk₂) (D.edgeGrid a e).grid := by
    have w := C.third.on_generator faces₃ j e
    rw [C.cube_generator] at w
    exact (D.include₃.natural _ _).symm.trans ((congrArg D.include₃.app w).trans
      (congrArg D.include₂.app (h e)))
  obtain ⟨p,e⟩ := D.volume_onto a _ k
  exact ⟨⟨p,.atom ⟨j,e⟩⟩,e⟩

noncomputable abbrev top := D.volumes.after D.changes

/-- The final layer contains all four-cells over the selected boundaries. -/
noncomputable def selected : Four where
  O := C.graph.Obj
  one := D.paths.layer
  two := D.diagrams.layer
  three := D.changes.layer
  four := D.top.vertices

noncomputable abbrev Frame := D.changes.layer.Ends

def flank (a : D.Frame) (e : Bool) : D.changes.X a.wall := if e then a.tgt else a.src

noncomputable def forgetChanges (a : D.Frame) : NatMap (D.top.nerve a) D.H₄ :=
  Closed.includeHom (C := theta 0) (D.forgetGrids a.wall) (D.changes.val _ a.src)
    (D.changes.val _ a.tgt)

theorem closed₄ (a : D.Frame) : Closed (D.forgetChanges a) :=
  Closed.inner (C := theta 0) (D.closed₃ a.wall) _ _

noncomputable def tile {a} (t : D.top.vertices.X a) :
    D.nerve.obj (topGlobe 4).obj := (D.forgetChanges a).app (x := (theta 0).pt) t

theorem tile_injective (a) : Function.Injective (D.tile (a := a)) :=
  (D.closed₄ a).one _

end Ambient
end WeakUnits.Rewriting.Computad
