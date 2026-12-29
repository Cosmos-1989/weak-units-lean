module
public import Geometry.DiagonalKanAdjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

@[expose] public section

/-! # A Quillen equivalence criterion when the left adjoint detects all weak equivalences -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory HomotopicalAlgebra
noncomputable section
universe v w u t
variable {A : Type u} {B : Type t} [Category.{v} A] [Category.{w} B]
  [ModelCategory A] [ModelCategory B] {L : A ⥤ B} {R S : B ⥤ A}

/-- The lifting conditions for both adjoints and the adjoint map test.
We prove the test for every source. Thus it applies in particular to every
cofibrant source. The left adjoint preserves and reflects weak equivalences
on all objects. -/
structure QuillenEquivalence (a : L ⊣ R) : Prop where
  left : ∀ {X Y} (f : X ⟶ Y), Cofibration f → Cofibration (L.map f)
  weak : ∀ {X Y} (f : X ⟶ Y), WeakEquivalence f ↔ WeakEquivalence (L.map f)
  right : ∀ {X Y} (p : X ⟶ Y), Fibration p → Fibration (R.map p)
  trivial : ∀ {X Y} (p : X ⟶ Y), Fibration p → WeakEquivalence p → WeakEquivalence (R.map p)
  test : ∀ {X Y}, IsFibrant Y → ∀ f : L.obj X ⟶ Y,
    WeakEquivalence f ↔ WeakEquivalence (a.homEquiv X Y f)

theorem of_left (a : L ⊣ R)
    (c : ∀ {X Y} (f : X ⟶ Y), Cofibration f → Cofibration (L.map f))
    (w : ∀ {X Y} (f : X ⟶ Y), WeakEquivalence f ↔ WeakEquivalence (L.map f))
    (e : ∀ {X Y}, IsFibrant Y → ∀ f : L.obj X ⟶ Y,
      WeakEquivalence f ↔ WeakEquivalence (a.homEquiv X Y f)) : QuillenEquivalence a := by
  refine ⟨c,w,?_,?_,e⟩
  · intro X Y p k
    rw [fibration_iff,← trivialCofibrations_rlp]
    intro U V i h
    obtain ⟨l,t⟩ := (mem_trivialCofibrations_iff _).mp h
    have m := c i l
    have v := (w i).mp t
    exact (a.hasLiftingProperty_iff i p).mp (by infer_instance)
  intro X Y p k b
  apply ((mem_trivialFibrations_iff _).mp ?_).2
  rw [← cofibrations_rlp]
  intro U V i h
  have m := c i ((cofibration_iff _).mpr h)
  exact (a.hasLiftingProperty_iff i p).mp (by infer_instance)

end
end WeakUnits.Geometry.Sites.Rectangular
