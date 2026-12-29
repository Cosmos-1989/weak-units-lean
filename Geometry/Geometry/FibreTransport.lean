module
public import Geometry.TupleRowsWeak
public import Geometry.PresentedAdjunction

@[expose] public section

/-! # Inverting the endpoint inclusions of a family up to natural homotopy -/
namespace WeakUnits.Geometry.Sites.Transport
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Presented (fibrantDiagrams)
noncomputable section
variable {I : Theta.Cat} {A B C D E T : Full I}

theorem eq_of_restrict {u : A ⟶ B} (w : pointwise I u) (h : Fibrant T)
    {f g : B ⟶ T} (e : component (u ≫ f) = component (u ≫ g)) :
    component f = component g :=
  (Presented.pre_bijective (T := T) u (((fibrantDiagrams I).read_test _).mp
    ((Presented.basic_iff _).mpr w) _ ((fibrant_iff T).mp h))).1
    (a₁ := (project I).map f) (a₂ := (project I).map g) e

theorem weak {u : A ⟶ B} :
    letI := Recognition.model (fibrantDiagrams I)
    WeakEquivalence u ↔ pointwise I u :=
  (Recognition.equivalences (fibrantDiagrams I) u).trans (Presented.basic_iff u)

theorem retract {u : A ⟶ B} (m : Mono u) (w : pointwise I u) (a : Fibrant A) :
    ∃ r : B ⟶ A, u ≫ r = 𝟙 A ∧ pointwise I r := by
  let := Recognition.model (fibrantDiagrams I)
  have l : HasLiftingProperty u (terminal.from A) :=
    (Recognition.terminal_iff (fibrantDiagrams I) A).mpr a _
      ⟨m,(Presented.basic_iff _).mpr w⟩
  have s : CommSq (𝟙 A) u (terminal.from A) (terminal.from B) := ⟨by subsingleton⟩
  have wu := weak.mpr w
  exact ⟨s.lift,s.fac_left,weak.mp (weakEquivalence_of_precomp_of_fac s.fac_left)⟩

theorem across {u : A ⟶ C} {v : B ⟶ C} (wu : pointwise I u) (wv : pointwise I v)
    (m : Mono v) (b : Fibrant B) :
    ∃ r : C ⟶ B, v ≫ r = 𝟙 B ∧ pointwise I (u ≫ r) ∧
      ∀ {T : Full I} (_ : Fibrant T) (f : C ⟶ T),
        component ((u ≫ r) ≫ v ≫ f) = component (u ≫ f) := by
  let := Recognition.model (fibrantDiagrams I)
  obtain ⟨r,e,w⟩ := retract m wv b
  have hu := weak.mpr wu
  have hr := weak.mpr w
  refine ⟨r,e,weak.mp (by infer_instance),?_⟩
  intro T h f
  rw [Category.assoc]
  exact congrArg (SSet.mapπ₀ (pre u T)) (eq_of_restrict wv h
    (f := r ≫ v ≫ f) (g := f) (by rw [← Category.assoc,e,Category.id_comp]))

end
end WeakUnits.Geometry.Sites.Transport
