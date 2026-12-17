module
public import WeakUnits.SelectedTop

@[expose] public section

/-! # Identifying the globular top fibre with the fixed-boundary nerve fibre -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

variable (J : SetIso C.nerve₃ (D.nerve.pull (Reduction.top 3).i))

noncomputable def topPair (a : D.Frame) : TopPair C.nerve₃ where
  side e := J.inv.app (x := (topGlobe 3).obj) (D.change (D.flank a e))
  agree := by
    intro x f h
    have n : ¬ (Support.thetaSystem 4).active ((Reduction.top 3).i.map f) :=
      fun u => h ((GlobeFaces.include_active 3 f).mp u)
    erw [← J.inv.natural,← J.inv.natural]
    exact congrArg J.inv.app (D.parallel a _ n)

theorem topPair_face (a : D.Frame) (e) :
    J.to.app ((D.topPair J a).side e) = D.change (D.flank a e) := J.right _

noncomputable def cells {a} (t : D.selected.four.X a) :
    TopPair.Cells D.nerve J (D.topPair J a) :=
  ⟨D.tile t,fun e => (D.tile_face t e).trans (D.topPair_face _ _ _).symm⟩

theorem cells_bijective (a : D.Frame) :
    Function.Injective (D.cells J (a := a)) ∧
      ∀ t : TopPair.Cells D.nerve J (D.topPair J a), ∃ p, D.cells J p = t := by
  refine ⟨fun _ _ h => D.tile_injective a (congrArg (fun t : TopPair.Cells D.nerve J (D.topPair J a) => t.val) h),?_⟩
  intro t
  obtain ⟨p,h⟩ := D.tile_onto a t.val (fun e => (t.property e).trans (D.topPair_face _ _ _))
  exact ⟨p,Subtype.ext h⟩

end Ambient
end WeakUnits.Rewriting.Computad
