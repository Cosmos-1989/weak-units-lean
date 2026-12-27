module
public import Geometry.SmallInternalHom
public import Geometry.DiagramKanModel
public import Geometry.StandardEquivalences
public import WeakUnits.KanMonos

@[expose] public section

/-! # Weak equivalences detected on Mathlib internal homs into Kan complexes -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Small
open SSet MonoidalCategory
variable {K L M : SSet.{0}} {X Y Z : Pasting.Simp}

/-- Kan–Quillen weak equivalences, defined by derived mapping spaces.
Every simplicial set is cofibrant, so only the test object needs fibrancy. -/
def weak : MorphismProperty SSet.{0} :=
  fun _ _ f => ∀ Z : SSet.{0}, KanComplex Z →
    Large.IsHomotopyEquivalence ((MonoidalClosed.pre f).app Z)

theorem weak_iff (f : K ⟶ L) : weak f ↔ Pasting.KanTest (extract f) := by
  have w (Z : SSet.{0}) :
      Pasting.HEquiv (Pasting.Functions.pre (extract f) (fromSet Z)) ↔
        Large.IsHomotopyEquivalence ((MonoidalClosed.pre f).app Z) :=
    on_arrow.symm.trans (square _ _ (internal_pre f Z))
  exact ⟨fun h {Z} k => (w (diagram Z)).mpr (h _ (kan k)),
    fun h Z k => (w Z).mp (h (kan_iff.mp k))⟩

theorem weak_map (f : K ⟶ L) : weak f ↔ Pasting.WeakMap (extract f) :=
  (weak_iff f).trans (Pasting.weakMap_iff _).symm

theorem weak_between (f : K ⟶ L) (k : KanComplex K) (l : KanComplex L) :
    weak f ↔ Large.IsHomotopyEquivalence f :=
  (weak_iff f).trans (Iff.trans
    ⟨fun h => h.detect (kan_iff.mp k) (kan_iff.mp l),Pasting.KanTest.of_equiv⟩ equivalence.symm)

theorem weak_by_replacement (f : K ⟶ L) :
    weak f ↔ Large.IsHomotopyEquivalence (Sites.Right.model.map f) :=
  (weak_iff f).trans ((Sites.Right.detects f).symm.trans equivalence.symm)

theorem weak_realization (f : K ⟶ L) (h : weak f) : Standard.Equivalence f :=
  Standard.of_test ((weak_iff f).mp h)

theorem replacement (K : SSet.{0}) :
    Mono (Sites.Right.start.app K) ∧ weak (Sites.Right.start.app K) ∧
      KanComplex (Sites.Right.model.obj K) :=
  ⟨Sites.Right.start_mono _,(weak_iff _).mpr (Sites.Right.start_weak _),
    kan_iff.mpr (Sites.Right.start_kan _)⟩

end Small
end
end WeakUnits.Geometry
