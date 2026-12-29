module
public import Geometry.PresheafModelStructure
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

@[expose] public section

/-! # Identification of all fibrant objects and weak equivalences on them -/
namespace WeakUnits.Geometry.Sites.Recognition
open CategoryTheory Limits Opposite MorphismProperty
open Theta
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I}

open WeakUnits.Geometry.Recognition
variable (P : Presented I)
open HomotopicalAlgebra

theorem terminal_iff (X : Full I) : (acyclic P).rlp (terminal.from X) ↔ P.models X := by
  rw [P.agrees.objects,P.theory.fibrant_iff]
  constructor
  · intro h A B i m l a
    have : HasLiftingProperty (transform i) (terminal.from X) :=
      h _ ⟨(mono_iff _).mpr m,(P.read_test _).mpr l⟩
    have s : CategoryTheory.CommSq (maps (simplicial A) X a) (transform i) (terminal.from X)
        (terminal.from (simplicial B)) := ⟨by subsingleton⟩
    exact ⟨readMap s.lift,congrArg readMap s.fac_left⟩
  intro h A B i m
  constructor
  intro a b _
  obtain ⟨d,e⟩ := h (readMap i) ((mono_iff _).mp m.1) ((P.read_test _).mp m.2) (readMap a)
  exact ⟨⟨maps B X d,read_injective e,by subsingleton⟩⟩

theorem fibrant (X : Full I) : letI := model P
    IsFibrant X ↔ P.models X := by
  let := model P
  exact (fibration P (terminal.from X)).trans (terminal_iff P X)

theorem cofibrant (X : Full I) : letI := model P
    IsCofibrant X := by
  let := model P
  apply (left P (initial.to X)).mpr
  apply (mono_iff _).mpr
  intro x n t
  exact Empty.elim (((readMap (initial.to (simplicial (Site.discrete I Empty).const))).val x).app t)

theorem on_fibrants (f : A ⟶ B) : letI := model P
    IsFibrant A → IsFibrant B → (WeakEquivalence f ↔ pointwise I f) := by
  let := model P
  intro a b
  exact (equivalences P f).trans
    (P.on_models f ((fibrant P A).mp a) ((fibrant P B).mp b))

theorem replacement (X : Full I) : letI := model P
    IsFibrant (P.replacement.obj X) ∧ Cofibration (P.unit.app X) ∧
      WeakEquivalence (P.unit.app X) := by
  let := model P
  exact ⟨(fibrant P _).mpr (P.replaced X),(left P _).mpr (P.unit_mono X),
    (equivalences P _).mpr (P.unit_tested X)⟩

end
end WeakUnits.Geometry.Sites.Recognition
