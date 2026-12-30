module
public import WeakUnits.DefinitionSevenLocalizedArrows

@[expose] public section

/-! # All localized arrows are strict roofs with a cellular cover on the left -/
namespace WeakUnits.Cells.DefinitionSeven
open Theta.Indexed (CoversAll)
open Native.FourNerve
noncomputable section
variable {A B C D : source.Obj}
open Ordinary (Relative UnitArrow)
open Theta.Direct (spaces weak_iff)
open Theta.Positive (Related)
open Theta.Direct.Local (same_iff representative represents_unit)

def Cover (u : source.Hom A B) := CoversAll u.val

theorem denominators : Relative.Denominators source (@Cover) where
  ident A := CoversAll.identity A.val
  comp := by
    intro _ _ _ u v h k
    exact CoversAll.comp h k
  square := by
    intro _ _ _ u v h
    let P := pullback u v h
    exact ⟨P.src,P.fst,P.snd,P.covers,P.comm⟩
  undo := by
    intro A B u e
    let w := source.invert u e
    obtain ⟨C,s,t,h,_,r⟩ := strict_cover_span (A := B) (B := A) w.inv
      ⟨w.to,w.counit,w.unit⟩
    exact ⟨C,s,t,h,r⟩

structure Roof (A B : source.Obj) where
  src : source.Obj
  left : source.Hom src A
  right : source.Hom src B
  cover : CoversAll left.val

namespace Roof

def value (r : Roof A B) : source.loc.Hom A B :=
  Relative.fraction r.left r.right (dk_of_cover r.cover)

theorem comm (r : Roof A B) :
    source.loc.mul (source.embed.map r.left) r.value = source.embed.map r.right :=
  Relative.fraction_comm _ _ _

theorem eq_iff (r : Roof A B) (z : source.loc.Hom A B) :
    r.value = z ↔ source.loc.mul (source.embed.map r.left) z = source.embed.map r.right :=
  Relative.fraction_eq _ _

theorem surjective (A B : source.Obj) : Function.Surjective (@value A B) := by
  intro z
  obtain ⟨C,u,v,e,h⟩ := denominators.roof z
  exact ⟨⟨C,u,v,e⟩,(Relative.fraction_eq _ _).mpr h⟩

end Roof

end
end WeakUnits.Cells.DefinitionSeven
