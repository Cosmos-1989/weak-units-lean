module
public import Geometry.FullDiagrams

@[expose] public section

/-! # Injective fibrancy on Mathlib simplicial presheaves -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

def Fibrant (F : Full C) : Prop :=
  ∀ {G H : Full C} (i : G ⟶ H), Mono i → pointwise C i →
    ∀ f : G ⟶ F, ∃ g : H ⟶ F, i ≫ g = f

theorem fibrant_iff (F : Full C) : Fibrant F ↔ InjectiveFibrant (read F) := by
  rw [← Pasting.injective_iff]
  constructor
  · intro h A B a m w b
    obtain ⟨c,e⟩ := h (transform a) ((mono_iff _).mpr m)
      ((pointwise_iff _).mpr w) (target _ F b)
    exact ⟨readMap c,congrArg readMap e⟩
  intro h G H i m w f
  obtain ⟨b,e⟩ := h (readMap i) ((mono_iff i).mp m) ((pointwise_iff i).mp w) (readMap f)
  exact ⟨maps H F b,read_injective e⟩

theorem Fibrant.values (h : Fibrant F) (i) : SSet.KanComplex (F.obj i) :=
  Small.kan_iff.mpr (object_kan ((fibrant_iff F).mp h) i.unop)

theorem pointwise_equivalence (f : F ⟶ G) (h : Fibrant F) (k : Fibrant G) :
    pointwise C f ↔ ∀ i, Large.IsHomotopyEquivalence (f.app i) :=
  forall_congr' fun i => Small.weak_between _ (h.values i) (k.values i)

theorem pointwise_fibrant (f : F ⟶ G) (h : Fibrant F) (k : Fibrant G) :
    pointwise C f ↔ ∀ x, Pasting.HEquiv ((readMap f).val x) :=
  (pointwise_equivalence f h k).trans
    ⟨fun w x => Small.equivalence.mp (w (op x)),
      fun w i => Small.equivalence.mpr (w i.unop)⟩

theorem pointwise_realized (f : F ⟶ G) (h : pointwise C f) (i) :
    Standard.Equivalence (f.app i) := Small.weak_realization _ (h i)

end Sites

end
end WeakUnits.Geometry
