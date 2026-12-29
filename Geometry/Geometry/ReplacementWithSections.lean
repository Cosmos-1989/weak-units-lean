module
public import Geometry.ChosenModelFillers

@[expose] public section

/-! # Prescribed extension operators for arbitrary small families of trivial cofibrations -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PrescribedFillers
variable {I : Theta.Cat} {A B T : Full I} {J : Type} (P : Presented I)
    {K L : J → Full I} (u : ∀ j, K j ⟶ L j)
open WeakUnits.Geometry.Sites.Recognition
variable (h : ∀ j, acyclic P (u j))
def tests (h : ∀ j, acyclic P (u j)) (j : J) : SmallObject.Test I :=
  ⟨read (K j),read (L j),readMap (u j),(mono_iff _).mp (h j).1⟩

theorem valid (j : J) : P.tested (transform (tests P u h j).inc) :=
  (P.read_test _).mpr ((P.read_test _).mp (h j).2)

abbrev extended (h : ∀ j, acyclic P (u j)) :=
  supplemented P (tests P u h) (valid P u h)

/-- The indexing family may include the same map any number of times. -/
structure Replacement (P : Presented I) (u : ∀ j, K j ⟶ L j) where
  R : Full I ⥤ Full I
  unit : 𝟭 (Full I) ⟶ R
  fibrant : ∀ X, P.models (R.obj X)
  trivial : ∀ X, acyclic P (unit.app X)
  filler : ∀ j, R ⋙ coyoneda.obj (op (K j)) ⟶ R ⋙ coyoneda.obj (op (L j))
  restrict : ∀ j, filler j ≫ Functor.whiskerLeft R (coyoneda.map (u j).op) = 𝟙 _

def chosen (h : ∀ j, acyclic P (u j)) (j : J)
    (a : K j ⟶ (extended P u h).replacement.obj A) :
    L j ⟶ (extended P u h).replacement.obj A :=
  maps _ _ (Entire.Fill.choose (enlargedTests P (tests P u h))
    (X := read A) (.inr j) (readMap a))

theorem preserved_chosen (j : J) (f : A ⟶ B) (a : K j ⟶ (extended P u h).replacement.obj A) :
    chosen P u h j a ≫ (extended P u h).replacement.map f =
      chosen P u h j (a ≫ (extended P u h).replacement.map f) :=
  read_injective (Entire.Fill.preserved (enlargedTests P (tests P u h))
    (readMap f) (.inr j) (readMap a))

def replacement (h : ∀ j, acyclic P (u j)) : Replacement P u where
  R := (extended P u h).replacement
  unit := (extended P u h).unit
  fibrant := (extended P u h).replaced
  trivial X := ⟨(extended P u h).unit_mono X,(extended P u h).unit_tested X⟩
  filler j := {
    app _ := ↾(chosen P u h j)
    naturality _ _ f := ConcreteCategory.hom_ext _ _
      (fun a => (preserved_chosen P u h j f a).symm) }
  restrict j := by
    ext X a
    exact read_injective (Entire.Fill.restrict_choice (enlargedTests P (tests P u h))
      (X := read X) (.inr j) (readMap a))

theorem exists_replacement :
    letI := WeakUnits.Geometry.Sites.Recognition.model P
    (∀ j, trivialCofibrations (Full I) (u j)) → Nonempty (Replacement P u) :=
  fun k => ⟨replacement P u k⟩

end PrescribedFillers
end
end WeakUnits.Geometry.Sites
