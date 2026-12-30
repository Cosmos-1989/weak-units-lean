module
public import Geometry.FamilyWeakEquivalences
public import Geometry.Realization
public import WeakUnits.PureHomotopyFibre

@[expose] public section

/-! # Pullbacks of the small path model in Mathlib simplicial sets -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Based
open Pasting
open Pasting.Fillers (between finish head basepoint)
variable {X Y Z : Pasting.Simp}

theorem fork (p : Pasting.Map X Z) (q : Pasting.Map Y Z) :
    IsPullback (arrow (Fork.first p q)) (arrow (Fork.last p q)) (arrow p) (arrow q) := by
  apply IsPullback.mk'
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t => t.meet
  · intro T f g e d
    apply SSet.hom_ext
    intro n
    exact ConcreteCategory.hom_ext _ _ fun t =>
      Fork.Pair.ext (ConcreteCategory.congr_hom (NatTrans.congr_app e n) t)
        (ConcreteCategory.congr_hom (NatTrans.congr_app d n) t)
  intro T f g e
  let r : T ⟶ diagram (Fork.obj p q) :=
    { app := fun n => ↾fun t =>
        ⟨f.app n t,g.app n t,ConcreteCategory.congr_hom (NatTrans.congr_app e n) t⟩
      naturality := fun _ _ u => ConcreteCategory.hom_ext _ _ fun t =>
        Fork.Pair.ext (ConcreteCategory.congr_hom (f.naturality u) t)
          (ConcreteCategory.congr_hom (g.naturality u) t) }
  exact ⟨r,SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl,
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

end Based
end
end WeakUnits.Geometry.KanQuillen
