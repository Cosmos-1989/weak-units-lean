module
public import Geometry.NerveDerivedAdjunction

@[expose] public section

/-! # When both functors are homotopical the ordinary unit already suffices -/
namespace WeakUnits.Geometry.Localization.Derived
open CategoryTheory Opposite Categories MonoidalCategory
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Joyal.Flow
open Joyal.Prism (endAt atPoint Good)
open SimplicialHo (named diagrams Related)
open CategoryTheory (nerveMap)
variable {C D : Relative.{1,0}}
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
    {F : Base C ⥤ Base D} {G : Base D ⥤ Base C} {S : Base D ⥤ Base D}
    {L : quasi C ⟶ quasi D} {R : quasi D ⟶ quasi C}
    {w : Δ[1] ⊗ quasi C ⟶ quasi C}
omit [(weak C).IsMultiplicative] [(weak D).IsMultiplicative] in
theorem strict_unit (d : F ⊣ G) : transposed d (𝟙 (𝟭 (Base D))) = d.unit := by
  ext x
  change d.unit.app x ≫ G.map (𝟙 (F.obj x)) = d.unit.app x
  erw [G.map_id,Category.comp_id]

theorem strict_adjunction (d : F ⊣ G)
    (l : quasiUnit C ≫ L = raw F) (r : quasiUnit D ≫ R = raw G)
    (p : UnitPrism d.unit (L ≫ R) w) :
    Adjoint L R w := by
  refine adjunction d (𝟙 (𝟭 (Base D))) l r (fun x => (weak D).id_mem x) ?_ ?_
  · intro x
    change weak C (G.map (𝟙 x))
    rw [G.map_id]
    exact (weak C).id_mem _
  · rw [strict_unit]
    exact p

theorem square {H : Base D ⥤ Base C} (l : quasiUnit C ≫ L = raw F)
    (r : quasiUnit D ≫ R = raw H) :
    quasiUnit C ≫ L ≫ R = raw (F ⋙ H) := by
  rw [← Category.assoc,l,raw,Category.assoc,r]
  rfl

theorem units (d : F ⊣ G) (l : quasiUnit C ≫ L = raw F)
    (r : quasiUnit D ≫ R = raw G) :
    ∃ w, UnitPrism d.unit (L ≫ R) w ∧ Adjoint L R w := by
  obtain ⟨w,p⟩ := unit_prism d.unit (square l r)
  exact ⟨w,p,strict_adjunction d l r p⟩

end
end WeakUnits.Geometry.Localization.Derived
