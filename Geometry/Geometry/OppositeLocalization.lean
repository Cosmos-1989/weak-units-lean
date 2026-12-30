module
public import Geometry.ReversedEquivalences

@[expose] public section

/-! # The opposite of an infinity-categorical localization -/
namespace WeakUnits.Geometry.Joyal.Reversal
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related atBit interval)
variable {X Y Z T : SSet.{u}} {n : ℕ}
open Marked (IsLocalization Inverts ExtensionTest)
variable {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}
def marks (W : X _⦋1⦌ → Prop) (e : X.op _⦋1⦌) := W (opObjEquiv e)

theorem arrows [Y.Quasicategory] (h : Inverts W i) :
    Inverts (marks W) (opFunctor.map i) :=
  fun e k => reverse_edge (h (opObjEquiv e) k)

theorem invert_turn [T.Quasicategory] {f : X.op ⟶ T}
    (h : Inverts (marks W) f) : Inverts W (turn f) :=
  fun e k => reverse_edge (h (opObjEquiv.symm e) k)

theorem unique (h : IsLocalization W i) [T.Quasicategory] {f g : Y.op ⟶ T}
    (r : Related (opFunctor.map i ≫ f) (opFunctor.map i ≫ g)) : Related f g := by
  let _ := opposite_quasi T
  have k := turned r
  rw [turn_comp,turn_comp] at k
  exact restored (h.uniqueness k)

theorem opposite (h : IsLocalization W i) :
    IsLocalization (marks W) (opFunctor.map i) := by
  let _ := h.target
  refine Marked.localization_iff.mpr ⟨opposite_quasi _,arrows h.arrows,?_,unique h⟩
  intro T _ f e
  let _ := opposite_quasi T
  obtain ⟨g,r⟩ := h.factor (invert_turn e)
  exact ⟨back g,restored r⟩

theorem opposite_test (h : ExtensionTest W i) :
    ExtensionTest (marks W) (opFunctor.map i) := by
  let _ := h.target
  refine ⟨opposite_quasi _,arrows h.arrows,?_,?_⟩
  · intro T _ f e
    let _ := opposite_quasi T
    obtain ⟨g,r⟩ := h.extend _ (invert_turn e)
    exact ⟨back g,congrArg back r⟩
  intro T _ f g p
  apply unique h.localization
  rw [p]
  exact SimplicialHo.Related.refl _

end
end WeakUnits.Geometry.Joyal.Reversal
