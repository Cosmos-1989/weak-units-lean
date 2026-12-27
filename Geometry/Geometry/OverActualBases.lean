module
public import Geometry.BaseAdjunction
public import Geometry.FunctorRealization

@[expose] public section

/-! # Changing the base of a presentation and identifying the projection -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

variable {A B D T : Type} [SmallCategory A] [SmallCategory B]
    [SmallCategory D] [SmallCategory T]

def reindex (F : B ⥤ Cat.{0,0}) (e : IsoCat A B) (p : IsoCat D (Grothendieck F)) :
    IsoCat D (Grothendieck (e.functor ⋙ F)) :=
  p.trans (preIso F e).symm

theorem over_actual (F : B ⥤ Cat.{0,0}) (e : IsoCat A B) (p : IsoCat D (Grothendieck F))
    (g : D ⥤ A) (h : p.functor ⋙ Grothendieck.forget F = g ⋙ e.functor) :
    (reindex F e p).functor ⋙ Grothendieck.forget (e.functor ⋙ F) = g := by
  apply e.comp_functor_injective
  change ((p.functor ⋙ (preIso F e).inverse) ⋙ _) ⋙ _ = _
  rw [CategoryTheory.Functor.assoc,← pre_projection,← CategoryTheory.Functor.assoc,
    CategoryTheory.Functor.assoc p.functor,(preIso F e).counit_eq,CategoryTheory.Functor.comp_id,h]

theorem RealizesEquivalence.target {g : D ⥤ B} (h : RealizesEquivalence g) (e : IsoCat B T) :
    RealizesEquivalence (g ⋙ e.functor) := by
  obtain ⟨w,r⟩ := h
  refine ⟨w.trans (classifyingIso e).toHomotopyEquiv,?_⟩
  have k : CategoryTheory.nerveMap (g ⋙ e.functor) =
      CategoryTheory.nerveMap g ≫ (nerveOfIso e).hom := rfl
  unfold realizeFunctor
  rw [k,CategoryTheory.Functor.map_comp]
  change (classifyingIso e).toContinuousMap.comp w.toFun = _
  rw [r]
  rfl

end
end WeakUnits.Geometry.Subdivision
