module
public import Geometry.HomotopyCancellation
public import Geometry.RaisedComponents
public import WeakUnits.TupleFrame

@[expose] public section

/-! # Composition and change of universe for the detected simplicial maps -/

namespace WeakUnits.Geometry.Bisimplicial.SegalFibre
open CategoryTheory Opposite Rezk.Kan
open scoped Simplicial
noncomputable section
variable {K L M : SSet.{1}} {f : K ⟶ L} {g : L ⟶ M}


universe u

theorem presented_nerve (X : SSet.{u}) : ∃ V : Tamsamani.Space.{u} 0, Large.nerve V = X := by
  refine ⟨Large.large X, CategoryTheory.Functor.ext (fun _ => rfl) ?_⟩
  intro a b d
  change X.map (Large.simplex (Large.delta d.unop)).op = X.map d
  rw [Large.simplex_delta,Quiver.Hom.op_unop]

theorem of_homotopy (h : Large.IsHomotopyEquivalence f) : Detected f := by
  obtain ⟨A,rfl⟩ := presented_nerve K
  obtain ⟨B,rfl⟩ := presented_nerve L
  exact detect ((Large.homotopy_equivalence (f := Large.back f)).mpr h)

theorem Detected.comp (a : Detected f) (b : Detected g) : Detected (f ≫ g) := by
  obtain ⟨A,rfl⟩ := presented_nerve K
  obtain ⟨B,rfl⟩ := presented_nerve L
  obtain ⟨C,rfl⟩ := presented_nerve M
  exact detect (((Large.homotopy_equivalence (f := Large.back f)).mpr a.homotopy).comp
    ((Large.homotopy_equivalence (f := Large.back g)).mpr b.homotopy))

theorem Detected.inverse (a : Detected f) :
    ∃ s : L ⟶ K, Detected s ∧ Large.Path (𝟙 K) (f ≫ s) ∧ Large.Path (𝟙 L) (s ≫ f) := by
  obtain ⟨s,p,q⟩ := a.homotopy
  exact ⟨s, of_homotopy ⟨f,q,p⟩,p,q⟩

open TupleFrame (enter leave)
variable {A B D : SSet.{0}}

abbrev liftSmall (p : A ⟶ B) : Large.upSet A ⟶ Large.upSet B :=
  Functor.whiskerRight p uliftFunctor.{1,0}

theorem lift_detected {p : A ⟶ B} (h : Large.IsHomotopyEquivalence p) :
    Detected (liftSmall p) := by
  obtain ⟨V,rfl⟩ := presented_nerve A
  obtain ⟨W,rfl⟩ := presented_nerve B
  have l : Invertible (leave V) := ⟨enter _,.refl _,.refl _⟩
  have r : Invertible (enter W) := ⟨leave _,.refl _,.refl _⟩
  have d := (Large.homotopy_equivalence (f := Large.back p)).mpr h
  exact detect ((l.comp d).comp r)

theorem lift_components (p : A ⟶ B) (x : SSet.π₀ A) :
    SSet.mapπ₀ (liftSmall p) (Large.raiseComponents A x) =
      Large.raiseComponents B (SSet.mapπ₀ p x) := by
  obtain ⟨v,rfl⟩ := SSet.π₀.mk_surjective x
  rfl

end
end WeakUnits.Geometry.Bisimplicial.SegalFibre
