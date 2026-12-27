module
public import Geometry.KanColimits
public import WeakUnits.PositiveWeakMaps

@[expose] public section

/-! # Invariance of the ordinary left Kan extension under all pointwise weak equivalences -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
namespace Sites
variable {C : Theta.Cat} {W : Wide C} {P Q : Positive.Space W}

namespace Extension
variable (R : Forms W) (F : PositiveDiagram W)

open Pasting (KanTest HEquiv)

/-- The weak equivalence test uses all Kan targets. -/
def objectwise {I : Type} [SmallCategory I] {F G : I ⥤ SSet.{0}} (a : F ⟶ G) :=
  ∀ i, KanTest (extract (a.app i))

theorem iso_test {X Y : SSet.{0}} (u : X ≅ Y) : KanTest (extract u.hom) := by
  intro K h
  apply KanTest.of_equiv _ h
  refine ⟨extract u.inv,?_,?_⟩
  · rw [← extract_comp,u.hom_inv_id]
    exact .refl _
  rw [← extract_comp,u.inv_hom_id]
  exact .refl _

variable {F} {G : PositiveDiagram W}

theorem on_sums {a : F ⟶ G} (h : objectwise a) : objectwise (induced R a) :=
  fun i {_} t => R.preserves_weak (readPositiveMap a) (fun x => h (op x)) i.unop t

include R in
theorem on_bar {a : F ⟶ G} (h : objectwise a) :
    objectwise (transform (Forms.barMap (readPositiveMap a))) :=
  fun i {_} t => Forms.bar_weak R (readPositiveMap a) (fun x => h (op x)) i.unop t

include R in
theorem on_standard {a : F ⟶ G} (h : objectwise a) : objectwise ((standard W).map a) := by
  have eq : (standard W).map a =
      (canonical R F).inv ≫ induced R a ≫ (canonical R G).hom := by
    rw [← canonical_naturality,Iso.inv_hom_id_assoc]
  rw [eq]
  intro i K k
  rw [NatTrans.comp_app,NatTrans.comp_app,extract_comp,extract_comp]
  exact KanTest.comp (iso_test (((canonical R F).app i).symm))
    (KanTest.comp (on_sums R h i) (iso_test ((canonical R G).app i))) k

end Extension
end Sites

open Sites Sites.Extension

/-- The ordinary functor is Mathlib's chosen left Kan extension.
The comparison from the simplicial replacement is natural over the
entire site and an objectwise deformation onto a section after realization. -/
theorem lemma_7_3 (n : ℕ) :
    (standard (site n)).PreservesMonomorphisms ∧
    (∀ {F G : PositiveDiagram (site n)} (a : F ⟶ G),
      objectwise a → objectwise ((standard (site n)).map a)) ∧
    ∀ (F : PositiveDiagram (site n)),
      (extend (Forms.thetaForms n) F).IsLeftKanExtension (unit (Forms.thetaForms n) F) ∧
      (∀ i, Fibrewise.Universal (component (Forms.thetaForms n) F i)) ∧
      ∀ {G : PositiveDiagram (site n)} (a : F ⟶ G),
        transform (Forms.barMap (readPositiveMap a)) ≫ augmentation (Forms.thetaForms n) G =
          augmentation (Forms.thetaForms n) F ≫ (standard (site n)).map a :=
  let R := Forms.thetaForms n
  ⟨preserves R,fun _ h => on_standard R h,fun F =>
    ⟨isLeftKanExtension R F,compare R F,augmentation_natural R⟩⟩

end
end WeakUnits.Geometry
