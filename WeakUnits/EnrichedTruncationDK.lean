module
public import WeakUnits.EnrichedOrdinaryFunctor
public import WeakUnits.ZeroComponents

@[expose] public section

/-! # The DK test by ordinary essential surjectivity and the realized hom arrows -/
namespace WeakUnits.Cells.Native.Enrichment.Actions
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
open Selection (on_point)
variable {A B C : Category n} {x y z : A.O}
variable (F : Functor A B)

theorem essential_iff : Ordinary.EssentiallySurjective (onCategory F) ↔
    ∀ y, ∃ x, Nonempty (Ordinary.Iso (truncation B) ((onCategory F).obj x) y) :=
  ⟨fun e y => let ⟨x,⟨i⟩⟩ := e y; ⟨x,⟨i.symm⟩⟩,
    fun e y => let ⟨x,⟨i⟩⟩ := e y; ⟨x,⟨i.symm⟩⟩⟩

theorem definition_7_1 : F.DK ↔ Ordinary.EssentiallySurjective (onCategory F) ∧
    ∀ x y, Pointwise (F.arr x y).send :=
  (dk F).trans (and_congr (essential_iff F).symm Iff.rfl)

theorem fully_faithful (e : ∀ x y, Pointwise (F.arr x y).send) :
    Ordinary.FullyFaithful (onCategory F) :=
  fun x y => Globular.Ground.bijective (e x y (theta n).pt)

theorem equivalence (e : F.DK) : Ordinary.Equivalence (onCategory F) :=
  ⟨fully_faithful F (((definition_7_1 F).mp e).2),((definition_7_1 F).mp e).1⟩

theorem detects : F.DK ↔ Ordinary.Equivalence (onCategory F) ∧
    ∀ x y, Pointwise (F.arr x y).send :=
  ⟨fun e => ⟨equivalence F e,((definition_7_1 F).mp e).2⟩,
   fun e => (definition_7_1 F).mpr ⟨e.1.2,e.2⟩⟩

end
end WeakUnits.Cells.Native.Enrichment.Actions
