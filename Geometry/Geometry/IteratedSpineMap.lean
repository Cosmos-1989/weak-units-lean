module
public import Geometry.SimplicialSpineLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

@[expose] public section

/-! # Transport of a composable-string cone without limits on the entire category -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n m : ℕ} {C D : Type 1} [Category.{0} C] [Category.{0} D]
variable (F : C ⥤ D) {U : SimplicialObject C} (S : Strings U m)

def applyStrings : Strings (U ⋙ F) m :=
  Multifork.ofι (diagram (U ⋙ F) m) (F.obj S.pt) (fun i => F.map (S.ι i)) (by
    intro j
    change F.map (S.ι ((line m).fst j)) ≫ F.map ((diagram U m).fst j) =
      F.map (S.ι ((line m).snd j)) ≫ 𝟙 _
    rw [← F.map_comp, S.condition, Category.comp_id]
    change F.map (S.ι ((line m).snd j) ≫ 𝟙 _) = F.map (S.ι ((line m).snd j))
    rw [Category.comp_id])

def appliedEquiv : IsLimit (S.map F) ≃ IsLimit (applyStrings F S) :=
  Multifork.isLimitEquivOfIsos (S.map F) (applyStrings F S)
    (Iso.refl _) (fun _ => Iso.refl _) (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun i => by
      change F.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rw [F.map_id])
    (fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)

def appliedLimit [PreservesLimit (diagram U m).multicospan F] (k : IsLimit S) :
    IsLimit (applyStrings F S) :=
  appliedEquiv F S (Multifork.isLimitMapOfPreserves S F k)

theorem appliedLift [PreservesLimit (diagram U m).multicospan F] (k : IsLimit S) :
    (appliedLimit F S k).lift (cone (U ⋙ F) m) = F.map (k.lift (cone U m)) := by
  apply Multifork.IsLimit.hom_ext (appliedLimit F S k)
  intro i
  refine ((appliedLimit F S k).fac (cone (U ⋙ F) m) (.left i)).trans ?_
  change restriction (U ⋙ F) m i = F.map (k.lift (cone U m)) ≫ F.map (S.ι i)
  refine Eq.trans ?_ (F.map_comp _ _)
  refine Eq.trans ?_ (congrArg F.map (k.fac (cone U m) (.left i))).symm
  cases i <;> rfl

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
