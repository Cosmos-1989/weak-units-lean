module
public import WeakUnits.StrictRoofPureComparison

@[expose] public section

/-! # Strict roofs for the homotopy category of the localization in Theorem 1.2 -/
namespace WeakUnits.Cells.DefinitionSeven
open Theta.Indexed (CoversAll)
open Native.FourNerve
noncomputable section
variable {A B C D : source.Obj}
open Ordinary (Relative UnitArrow)
open Theta.Direct (spaces weak_iff)
open Theta.Positive (Related)
open Theta.Direct.Local (same_iff representative represents_unit)

/-- Computation of the ordinary localization, including a prescribed
isomorphism, without a choice of model or a localization functor. -/
theorem strict_roofs :
    Ordinary.Equivalence Roof.toWords ∧
    (∀ (A B : source.Obj) (f : source.Hom A B),
      Roof.toWords.map (Roof.fromSource.map f) = source.embed.map f) ∧
    (∀ (A B : source.Obj) (z : source.loc.Hom A B),
      ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
        CoversAll u.val ∧ source.weak u ∧
        source.loc.mul (source.embed.map u) z = source.embed.map v ∧
        (UnitArrow (A := source.loc) z → CoversAll v.val ∧ source.weak v)) ∧
    (∀ (A B : source.Obj) (r s : Roof A B),
      r.value = s.value ↔ r.PathTest s (Roof.label B)) ∧
    ∀ (A B C : source.Obj) (r : Roof A B) (s : Roof B C),
      (r.comp s).value = source.loc.mul r.value s.value := by
  refine ⟨Roof.equivalence,fun _ _ => Roof.commutes,?_,fun _ _ => Roof.path_test,
    fun _ _ _ => Roof.comp_value⟩
  intro A B z
  by_cases t : UnitArrow (A := source.loc) z
  · obtain ⟨C,u,v,l,r,h⟩ := strict_cover_span z t
    exact ⟨C,u,v,l,dk_of_cover l,h,fun _ => ⟨r,dk_of_cover r⟩⟩
  obtain ⟨r,e⟩ := Roof.surjective A B z
  exact ⟨r.src,r.left,r.right,r.cover,dk_of_cover r.cover,(r.eq_iff z).mp e,
    fun h => False.elim (t h)⟩

end
end WeakUnits.Cells.DefinitionSeven
