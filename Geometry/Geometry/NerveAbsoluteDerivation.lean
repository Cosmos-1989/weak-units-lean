module
public import Geometry.NerveResolution

@[expose] public section

/-! # Absolute derived functors for simplicial localizations of relative categories -/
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
/-- A relative functor supplied in the ambient category notation. -/
def Preserves (F : Base C ⥤ Base D) :=
  ∀ ⦃x y : Base C⦄ (f : x ⟶ y), weak C f → weak D (F.map f)

def relative (F : Base C ⥤ Base D) (u : Preserves F) : RelFun C D where
  obj x := (F.obj ⟨x⟩).val
  map {x y} f := F.map (X := ⟨x⟩) (Y := ⟨y⟩) f
  one x := F.map_id ⟨x⟩
  mul {x y z} f g := F.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) f g
  weak {x y} f := u (x := ⟨x⟩) (y := ⟨y⟩) f

variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

def descend (F : Base C ⥤ Base D) (u : Preserves F) : quasi C ⟶ quasi D :=
  inducedQuasi (relative F u)

theorem triangle (F : Base C ⥤ Base D) (u : Preserves F) :
    quasiUnit C ≫ descend F u = raw F :=
  quasiUnit_natural (relative F u)

def Left (F : Base C ⥤ Base D) (B : quasi C ⟶ quasi D) : Prop :=
  ∃ e : quasiUnit C ≫ B = raw F, AbsoluteRight (quasiUnit C) (strictComparison e)

theorem left (F : Base C ⥤ Base D) (u : Preserves F) :
    Left F (descend F u) :=
  ⟨triangle F u,absolute_strict (isLocalization C) _⟩

variable {S : Base C ⥤ Base C} (η : 𝟭 (Base C) ⟶ S)

def Right (η : 𝟭 (Base C) ⟶ S) (F : Base C ⥤ Base D) (B : quasi C ⟶ quasi D) : Prop :=
  ∃ e : quasiUnit C ≫ B = (resolve η).op ≫ raw F,
    AbsoluteLeft (quasiUnit C) ((resolve η).comparison (raw F) (quasiUnit C) B e)

theorem right (w : ∀ x, weak C (η.app x)) (F : Base C ⥤ Base D)
    (u : Preserves (S ⋙ F)) (h : ∀ x, weak D (F.map (η.app (S.obj x)))) :
    Right η F (descend (S ⋙ F) u) := by
  have := isQuasi D
  refine ⟨triangle _ u,?_⟩
  exact (resolve η).absolute_comparison _ _ _ _ (marked_unit η w)
    (isLocalization C) (resolved_good η F h)

end
end WeakUnits.Geometry.Localization.Derived
