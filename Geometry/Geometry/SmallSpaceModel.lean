module
public import Geometry.SingleSite
public import Geometry.AcyclicLifting

@[expose] public section

/-! # A model category on Mathlib simplicial sets with the derived Kan mapping test -/
namespace WeakUnits.Geometry.SingleSite
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Sites (Shape Full)
noncomputable section
variable {K L A B : SSet.{0}}

abbrev P := Sites.Presented.fibrantDiagrams Theta.base

@[instance_reducible] def model : ModelCategory SSet.{0} := by
  let := Sites.Recognition.model P
  exact Transported.model diagrams

local instance : ModelCategory SSet.{0} := model
local instance : ModelCategory (Full Theta.base) := Sites.Recognition.model P

theorem weak (f : K ⟶ L) : WeakEquivalence f ↔ Small.weak f := by
  refine (Transported.weak diagrams f).trans
    ((Sites.Recognition.equivalences P _).trans ((Sites.Presented.basic_iff _).trans ?_))
  exact ⟨fun h => h star, fun h _ => h⟩

theorem left (f : K ⟶ L) : Cofibration f ↔ Mono f :=
  (Transported.left diagrams f).trans ((Sites.Recognition.left P _).trans
    ⟨fun h => diagrams.functor.mono_of_mono_map h,fun _ => inferInstanceAs (Mono (diagrams.functor.map f))⟩)

theorem cofibrant (K : SSet.{0}) : IsCofibrant K :=
  (Transported.cofibrant diagrams K).mpr (Sites.Recognition.cofibrant P _)

theorem cofibrations_eq : cofibrations SSet.{0} = MorphismProperty.monomorphisms SSet.{0} := by
  ext X Y f
  exact (cofibration_iff f).symm.trans (left f)

theorem weak_eq : weakEquivalences SSet.{0} = Small.weak := by
  ext X Y f
  exact (weakEquivalence_iff f).symm.trans (weak f)

theorem trivial_left : trivialCofibrations SSet.{0} = Small.Anodyne := by
  unfold trivialCofibrations
  rw [cofibrations_eq,weak_eq]

theorem right (p : K ⟶ L) : Fibration p ↔ Small.Anodyne.rlp p := by
  rw [fibration_iff,← trivialCofibrations_rlp,trivial_left]

theorem trivial_right : trivialFibrations SSet.{0} = Small.Trivial := by
  rw [← cofibrations_rlp,cofibrations_eq]

end
end WeakUnits.Geometry.SingleSite
