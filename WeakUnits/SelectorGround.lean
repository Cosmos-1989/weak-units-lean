module
public import WeakUnits.NativeSelector
public import WeakUnits.NativeZero
public import WeakUnits.OrderedSplits

@[expose] public section

/-! # The point resolution in dimension zero -/
namespace WeakUnits.Cells.Native.Labels
open Theta Theta.Site Theta.Positive
open Disks (globes)
open Realization (insert realize send Pointwise)
open Pasting (HEquiv discrete_iff)
open Theta.Positive.Selector
variable {B C : Type} {d k w v : Nat} {S : Signature B d w} {T : Signature C k v}

noncomputable section
namespace SelectorZero

def one := Native.constant (objects Unit) (site 0)

def markedOne : FamilyOf one := fun _ => ⟨fun j => Fin.elim0 j⟩

abbrev J := markedOne PUnit.unit

theorem point : Point J := by
  rintro ⟨⟩
  have e := ground_equivalence markedOne PUnit.unit (theta 0).pt
  exact HEquiv.cancel_left e (show HEquiv (Pasting.identity (Pasting.discrete Unit))
    from ⟨Pasting.identity _,.refl _,.refl _⟩)

variable {F : System S (site 0)} {G : System T (site 0)}
    (D : FamilyOf F) (E : FamilyOf G) (a : B) (b : C)

theorem pair : Compatible (D a) (E b) := by
  have h := Assembly.binary_complete (Realization.complete (D a)) (Realization.complete (E b))
  apply (Assembly.realized_iff _ _ h).mpr
  refine ⟨_,Realization.zero ?_ _⟩
  intro t
  have x := Pasting.Coordinates.onBase_equiv (ground_equivalence D a t) ((G.space b).obj t)
  have y := Pasting.Coordinates.onBase_equiv (ground_equivalence E b t) ((realize (D a)).obj t)
  exact (x.comp (.of_iso (Pasting.Translation.exchange _ _))).comp
    (y.comp (.of_iso (Pasting.Translation.exchange _ _)))

def choose (v : value F a) : Marking.Hom J (D a) where
  map :=
    { val t := by cases t; exact Pasting.onDiscrete (fun _ => v)
      natural := by
        intro x y m g h u
        cases x
        cases y
        cases g
        exact (F.unit v).symm }
  keep j := Fin.elim0 j

theorem criterion (f : Marking.Hom (D a) (E b)) :
    Pointwise (send f) ↔ Function.Injective ((f.map.val (theta 0).pt).app (m := 0)) ∧
      Function.Surjective ((f.map.val (theta 0).pt).app (m := 0)) := by
  have e := Pasting.test_discrete ((send f).val (theta 0).pt)
    ((f.map.val (theta 0).pt).app (m := 0))
    (object_kan (Realization.complete _).fibrant.injective _)
    (ground_equivalence D a _) (ground_equivalence E b _)
    (fun t => congrArg _ (congrArg (fun g : Mor (F.space a) (restrict (site 0) (realize (E b))) =>
      (Mor.val g (theta 0).pt).app (m := 0) t)
      (Realization.natural f)))
  exact ⟨fun h => e.mp (h _),fun h => by rintro ⟨⟩; exact e.mpr h⟩

end SelectorZero
end
end WeakUnits.Cells.Native.Labels
