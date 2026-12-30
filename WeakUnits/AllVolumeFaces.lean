module
public import WeakUnits.SubstitutionFullness

@[expose] public section

/-! # All pairs of volume faces have admissible images -/
namespace WeakUnits.Rewriting.Unmarked
open Theta Site Collapse NerveStep GlobularTest Computad Computad.HorizontalScreen
open Construction Construction.Tower
noncomputable section
variable {P P' : Rules} {Z : Three P} {Z' : Three P'}
    {C : Computad Z} {D : Computad Z'}
/-- Both sides of each volume generator are full. This uses the
complete histories of the computad, with no inductive generation
condition on the allowed diagrams. -/
theorem faces (C : Computad Z) :
    Admissible row faces₂ C.first.inc C.second.inc (C.third.side faces₃) := by
  constructor
  · intro i e
    have j : (faces₃.leg false).app (faces₂.face e) =
        (faces₃.leg true).app (faces₂.face e) :=
      Subtype.ext ((faces₃.meet _ _).mpr ⟨rfl,faces₂.misses e⟩)
    exact (C.third.on_side faces₃ i false (faces₂.face e)).symm.trans
      ((congrArg (C.third.boundary i).app j).trans (C.third.on_side faces₃ i true (faces₂.face e)))
  intro i e
  apply (HorizontalScreen.history_iff (C.cube_end i e) (C.cube_boundary i e)).mpr
  rw [(Z.side e).src]
  exact Z.full e i

theorem faces_image (m : Map₂ C D) :
    Admissible row faces₂ D.first.inc D.second.inc
      (fun i e => m.grid (C.cube_end i e)) := by
  constructor
  · intro i e
    exact (m.two.natural _ _).symm.trans
      ((congrArg m.two.app ((faces C).1 i e)).trans (m.two.natural _ _))
  intro i e
  exact (m.full_iff _).mpr ((faces C).2 i e)

end
end WeakUnits.Rewriting.Unmarked
