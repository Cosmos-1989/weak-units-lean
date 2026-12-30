module
public import Geometry.IteratedSegalTest
public import Geometry.NestedSegalPullbacks

@[expose] public section

/-! # Discrete objects are constant simplicial objects on discrete objects of the preceding category -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n m : ℕ} {C D : Type 1} [Category.{0} C] [Category.{0} D]
def DiscreteObject (P : ObjectProperty C) (U : SimplicialObject C) : Prop :=
  ∃ c, P c ∧ Nonempty ((Functor.const SimplexCategoryᵒᵖ).obj c ≅ U)

def Constant (Y : Rows n) : Prop :=
  ∃ O : Type, Nonempty ((Functor.const (Axis n)ᵒᵖ).obj O ≅ Y)

abbrev repeatRow {B : Type 1} [Category.{0} B] (x : B) :=
  (Functor.const SimplexCategoryᵒᵖ).obj x

theorem layers_constant (n : ℕ) (O : Type) :
    (layers n).obj ((Functor.const (Axis (n+1))ᵒᵖ).obj O) =
      repeatRow ((Functor.const (Axis n)ᵒᵖ).obj O) := rfl

theorem as_constant (Y : Outer n) :
    Constant ((flatten n).obj Y) ↔
    ∃ O : Type, Nonempty (repeatRow ((Functor.const (Axis n)ᵒᵖ).obj O) ≅ Y) := by
  constructor
  · rintro ⟨O,⟨e⟩⟩
    exact ⟨O,⟨eqToIso (layers_constant n O).symm ≪≫
      (layers n).mapIso e ≪≫ eqToIso (layers_flatten Y)⟩⟩
  rintro ⟨O,⟨e⟩⟩
  have u := flatten_layers ((Functor.const (Axis (n+1))ᵒᵖ).obj O)
  rw [layers_constant] at u
  exact ⟨O,⟨eqToIso u.symm ≪≫ (flatten n).mapIso e⟩⟩

theorem discrete_iff (F : C ⥤ Rows n) [F.Full] [F.Faithful]
    (P : ObjectProperty C) (p : ∀ c, P c ↔ Constant (F.obj c))
    (U : SimplicialObject C) :
    DiscreteObject P U ↔ Constant ((flatten n).obj (U ⋙ F)) := by
  rw [as_constant]
  constructor
  · rintro ⟨c,t,⟨e⟩⟩
    obtain ⟨O,⟨d⟩⟩ := (p _).mp t
    exact ⟨O,⟨(Functor.const SimplexCategoryᵒᵖ).mapIso d ≪≫
      (Functor.constComp _ c F).symm ≪≫ Functor.isoWhiskerRight e F⟩⟩
  rintro ⟨O,⟨e⟩⟩
  let d := e.app (op ⦋0⦌)
  refine ⟨U.obj (op ⦋0⦌),(p _).mpr ⟨O,⟨d⟩⟩,?_⟩
  exact ⟨((Functor.whiskeringRight _ _ _).obj F).preimageIso
    (Functor.constComp _ _ F ≪≫ (Functor.const SimplexCategoryᵒᵖ).mapIso d.symm ≪≫ e)⟩

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
