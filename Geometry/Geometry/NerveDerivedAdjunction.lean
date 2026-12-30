module
public import Geometry.DirectedDerivedAdjunction
public import Geometry.LocalizedUnitPrism

@[expose] public section

/-! # The transpose of replacement exhibits a derived adjunction of quasicategories -/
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
/-- The strict transpose of the resolution of the left adjoint. -/
def transposed (d : F ⊣ G) (η : 𝟭 (Base D) ⟶ S) : 𝟭 _ ⟶ F ⋙ S ⋙ G :=
  d.unit ≫ Functor.whiskerLeft F (Functor.whiskerRight η G)

omit [(weak D).IsMultiplicative] in
theorem triangle_unit (d : F ⊣ G) (η : 𝟭 (Base D) ⟶ S)
    (p : UnitPrism (transposed d η) (L ≫ R) w) :
    Triangle (cylinderMap d.unit ≫ quasiUnit C)
      (Δ[1] ◁ nerveMap F ≫ (resolve η).unit ≫ raw G) (Δ[1] ◁ quasiUnit C ≫ w) := by
  have e : Δ[1] ◁ nerveMap F ≫ (resolve η).unit ≫ raw G =
      cylinderMap (Functor.whiskerLeft F (Functor.whiskerRight η G)) ≫ quasiUnit C := by
    change Δ[1] ◁ nerveMap F ≫ cylinderMap η ≫ nerveMap G ≫ quasiUnit C = _
    rw [← Category.assoc _ (nerveMap G),Nerve.post,← Category.assoc,Nerve.pre]
  rw [e,p.restrict]
  exact (Nerve.triangle d.unit _).post _

theorem adjunction (d : F ⊣ G) (η : 𝟭 (Base D) ⟶ S)
    (l : quasiUnit C ≫ L = raw F) (r : quasiUnit D ≫ R = raw (S ⋙ G))
    (u : ∀ x, weak D (η.app x)) (v : ∀ x, weak C (G.map (η.app (S.obj x))))
    (p : UnitPrism (transposed d η) (L ≫ R) w) :
    Adjoint L R w := by
  refine Joyal.Flow.transfer (isLocalization C) (isLocalization D) l (Nerve.triangles d)
    (resolve η) (marked_unit η u) ?_ ?_ (resolved_good η G v) p.start p.finish
    (triangle_unit d η p)
  · change endAt _ 0 ≫ cylinderMap η ≫ raw G = _
    rw [← Category.assoc,cylinder_start]
    rfl
  · change endAt _ 1 ≫ cylinderMap η ≫ raw G = _
    rw [← Category.assoc,cylinder_end,r]
    rfl

end
end WeakUnits.Geometry.Localization.Derived
