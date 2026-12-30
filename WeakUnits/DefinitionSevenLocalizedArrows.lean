module
public import WeakUnits.CompleteThetaSaturation
public import WeakUnits.DefinitionSevenPullback
public import WeakUnits.RoofEquations

@[expose] public section

/-! # Realization of words in the recursive source and lifting specified isomorphisms -/
namespace WeakUnits.Cells.DefinitionSeven
open Theta.Indexed (CoversAll)
open Native.FourNerve
noncomputable section
variable {A B C D : source.Obj}
open Ordinary (Relative UnitArrow)
open Theta.Direct (spaces weak_iff)
open Theta.Positive (Related)
open Theta.Direct.Local (same_iff representative represents_unit)

theorem faithful : Ordinary.FullyFaithful realize.induced := localization.ordinary.1

theorem strict_equal (f g : source.Hom A B) :
    source.embed.map f = source.embed.map g ↔ Related (realize.map f) (realize.map g) := by
  refine Iff.trans ?_ (same_iff (X := realize.obj A) (Y := realize.obj B) (realize.map f) (realize.map g))
  exact ⟨fun h => congrArg realize.induced.map h,fun h => (faithful A B).1 h⟩

theorem saturated : Relative.Saturated source :=
  Relative.Saturated.of_detects (Theta.Direct.Local.saturated 4) realize detects.1

theorem strict_cover_span (z : source.loc.Hom A B) (h : UnitArrow (A := source.loc) z) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      CoversAll u.val ∧ CoversAll v.val ∧
      source.loc.mul (source.embed.map u) z = source.embed.map v := by
  obtain ⟨p,w,t⟩ := represents_unit (X := realize.obj A) (Y := realize.obj B)
    (realize.induced.map z) (h.map realize.induced)
  obtain ⟨C,u,v,l,r,c⟩ := covers_arrow (A := A) (B := B) p ((weak_iff p).mp w)
  refine ⟨C,u,v,l,r,(faithful C B).1 ?_⟩
  have k := (same_iff (X := realize.obj C) (Y := realize.obj B)
    ((spaces 4).mul (realize.map u) p) (realize.map v)).mpr c
  exact (realize.induced.mul _ _).trans
    ((congrArg (fun b => (spaces 4).loc.mul ((spaces 4).embed.map (realize.map u)) b) t.symm).trans
      (((spaces 4).embed.mul (realize.map u) p).symm.trans k))

end
end WeakUnits.Cells.DefinitionSeven
