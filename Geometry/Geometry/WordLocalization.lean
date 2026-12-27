module
public import Geometry.OrdinaryCategories

@[expose] public section

/-! # The localization of a relative category by words is a Mathlib localization -/

namespace WeakUnits.Geometry.Categories
open CategoryTheory
noncomputable section
universe u v w z

variable (C : Ordinary.Relative.{u,v})

theorem inverts : (weak C).IsInvertedBy (includeWords C) :=
  fun _ _ f h => (iso (C.invert f h)).isIso_hom

section
variable {C} {E : Type w} [Category.{z} E]

def inverses (F : Base C ⥤ E) (h : (weak C).IsInvertedBy F) :
    Ordinary.Relative.Inverts (C := C) (readFunctor F) where
  undo {x y} f k := by
    have : IsIso (F.map (X := ⟨x⟩) (Y := ⟨y⟩) f) := @h ⟨x⟩ ⟨y⟩ f k
    exact @CategoryTheory.inv E _ _ _ (F.map (X := ⟨x⟩) (Y := ⟨y⟩) f) this
  unit {x y} f k := by
    have : IsIso (F.map (X := ⟨x⟩) (Y := ⟨y⟩) f) := @h ⟨x⟩ ⟨y⟩ f k
    exact IsIso.hom_inv_id (F.map (X := ⟨x⟩) (Y := ⟨y⟩) f)
  counit {x y} f k := by
    have : IsIso (F.map (X := ⟨x⟩) (Y := ⟨y⟩) f) := @h ⟨x⟩ ⟨y⟩ f k
    exact IsIso.inv_hom_id (F.map (X := ⟨x⟩) (Y := ⟨y⟩) f)

def lift (F : Base C ⥤ E) (h : (weak C).IsInvertedBy F) : Words C ⥤ E :=
  toTarget (Ordinary.Relative.lift (readFunctor F) (inverses F h))

theorem factor (F : Base C ⥤ E) (h : (weak C).IsInvertedBy F) :
    includeWords C ⋙ lift F h = F :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

theorem uniqueness (F : Words C ⥤ E) (h : (weak C).IsInvertedBy (includeWords C ⋙ F)) :
    F = lift (includeWords C ⋙ F) h := by
  refine Functor.hext (fun _ => rfl) ?_
  rintro ⟨x⟩ ⟨y⟩ f
  apply heq_of_eq
  exact Ordinary.Relative.lift_unique (readFunctor (includeWords C ⋙ F)) (inverses _ h)
    (fun {x y} g => F.map (X := ⟨x⟩) (Y := ⟨y⟩) g) (fun _ => rfl)
    (fun {x y z} f g => F.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) f g) f

theorem followed (F : Words C ⥤ E) : (weak C).IsInvertedBy (includeWords C ⋙ F) := by
  intro x y f h
  have : IsIso ((includeWords C).map f) := inverts C f h
  exact F.map_isIso _

theorem cancel (F G : Words C ⥤ E) (e : includeWords C ⋙ F = includeWords C ⋙ G) :
    F = G := by
  have a := followed F
  have b := followed G
  refine (uniqueness F a).trans (Eq.trans ?_ (uniqueness G b).symm)
  exact (show ∀ (P Q : Base C ⥤ E) (p : (weak C).IsInvertedBy P)
      (q : (weak C).IsInvertedBy Q), P = Q → lift P p = lift Q q from
    fun _ _ _ _ h => by cases h; rfl) _ _ a b e
end

def universal (E : Type w) [Category.{z} E] :
    CategoryTheory.Localization.StrictUniversalPropertyFixedTarget (includeWords C) (weak C) E where
  inverts := inverts C
  lift := lift
  fac := factor
  uniq := cancel

instance isLocalization : (includeWords C).IsLocalization (weak C) :=
  Functor.IsLocalization.mk' _ _ (universal C _) (universal C _)

def wordEquivalence : (weak C).Localization ≌ Words C :=
  CategoryTheory.Localization.equivalenceFromModel (includeWords C) (weak C)

end
end WeakUnits.Geometry.Categories
