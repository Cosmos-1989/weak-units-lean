module
public import Geometry.Coordinates

@[expose] public section

/-! # The simplex charts cover the realization and determine its topology -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

theorem simplex_ext {f g : space X ⟶ B}
    (e : ∀ ⦃n⦄ (s : X.obj n) (p : Point n), f (atSimplex X s p) = g (atSimplex X s p)) :
    f = g := by
  obtain ⟨a,rfl⟩ := (adj X B).surjective f
  obtain ⟨b,rfl⟩ := (adj X B).surjective g
  apply congrArg (adj X B)
  apply Pasting.Map.ext
  intro n s
  apply (B.toSSetObjEquiv _).injective
  ext p
  exact (atSimplex_adj a s p).symm.trans ((e s p).trans (atSimplex_adj b s p))

/-- Induction on points works for arbitrary predicates, since the
adjunction also tests maps into the indiscrete two-point space. -/
theorem point_induction {P : space X → Prop}
    (e : ∀ ⦃n⦄ (s : X.obj n) (p : Point n), P (atSimplex X s p)) (x : space X) :
    P x := by
  let : TopologicalSpace Prop := ⊤
  have : IndiscreteTopology Prop := ⟨rfl⟩
  let f : space X ⟶ TopCat.of Prop := TopCat.ofHom ⟨P,continuous_of_indiscreteTopology⟩
  let g : space X ⟶ TopCat.of Prop := TopCat.ofHom (.const _ True)
  have h : f = g := simplex_ext (fun _ s p => propext (iff_true_intro (e s p)))
  exact of_eq_true (ConcreteCategory.congr_hom h x)

theorem simplex_surjective (x : space X) :
    ∃ (n : ℕ) (s : X.obj n) (p : Point n), atSimplex X s p = x :=
  point_induction (P := fun x => ∃ (n : ℕ) (s : X.obj n) (p : Point n), atSimplex X s p = x)
    (fun _ s p => ⟨_,s,p,rfl⟩) x

theorem continuous_iff_simplex (f : space X → B) :
    Continuous f ↔ ∀ ⦃n⦄ (s : X.obj n), Continuous (f ∘ atSimplex X s) := by
  refine ⟨fun h _ s => h.comp (atSimplex X s).continuous,fun h => ?_⟩
  let a : Pasting.Map X (singular B) := {
    app := fun s => (B.toSSetObjEquiv _).symm ⟨_,h s⟩
    natural := by
      intro m n u s
      apply (B.toSSetObjEquiv _).injective
      ext p
      exact congrArg f (atSimplex_act u s p)
  }
  have h' : (adj X B a).hom = (f : space X → B) := by
    funext x
    obtain ⟨n,s,p,rfl⟩ := simplex_surjective x
    exact atSimplex_adj a s p
  exact h' ▸ (adj X B a).hom.continuous

end
end WeakUnits.Geometry
