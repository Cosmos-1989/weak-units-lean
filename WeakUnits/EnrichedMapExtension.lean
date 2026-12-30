module
public import WeakUnits.EnrichedOuterMarking

@[expose] public section

/-! # Strict maps passing the hom and object tests extend uniquely to DK equivalences -/
namespace WeakUnits.Cells.Native.Enrichment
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
open Actions (Class rep mult identity valueAt)
variable {M : Model n}
namespace Multiplicative
open Globular.Products (onArrows)
open Actions (multiply)
variable (F : Multiplicative A B)
theorem unique {f g : Functor A B} (e : forget f = forget g) : f = g := by
  have h : ∀ (a : Multiplicative A B) (p q : a.Preserves), a.toFunctor p = a.toFunctor q :=
    fun _ _ _ => rfl
  have l : (forget f).Preserves := f.unit
  have k : (forget g).Preserves := g.unit
  change (forget f).toFunctor l = (forget g).toFunctor k
  revert l
  rw [e]
  exact fun _ => h _ _ _

theorem lifts : F.Preserves ↔ ∃ f : Functor A B, forget f = F ∧
    ∀ g : Functor A B, forget g = F → g = f :=
  ⟨fun e => ⟨F.toFunctor e,rfl,fun _ k => unique k⟩,
    fun ⟨f,e,_⟩ => F.extends_iff.mpr ⟨f,e⟩⟩

theorem dk_iff :
    ((∀ y, ∃ x, Extraction.Isomorphic B.op (F.obj x) y) ∧
      ∀ x y, Pointwise (F.arr x y).send) ↔
    ∃ f : Functor A B, forget f = F ∧ f.DK ∧ ∀ g : Functor A B, forget g = F → g = f := by
  constructor
  · rintro ⟨s,h⟩
    have e x y := (F.arr x y).criterion.mp (h x y)
    let f := F.toFunctor (F.automatic fun x => e x x)
    exact ⟨f,rfl,⟨s,e⟩,fun _ k => unique k⟩
  rintro ⟨f,rfl,e,_⟩
  exact ⟨e.1,fun x y => (f.arr x y).criterion.mpr (e.2 x y)⟩

end Multiplicative
end
end WeakUnits.Cells.Native.Enrichment
