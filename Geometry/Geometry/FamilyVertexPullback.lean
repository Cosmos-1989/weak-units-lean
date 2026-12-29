module
public import Geometry.TotalFibreTest
public import WeakUnits.FamilyLocalization

@[expose] public section

/-! # Strict fibres of the section model are pullbacks over the standard point -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}

def point (x : S.obj 0) : Δ[0] ⟶ diagram S where
  app m := ↾fun _ => S.constant x m.unop.len
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ =>
    (S.constant_natural x (operator f.unop)).symm

def forget (K : SSet.{0}) : K ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from K

theorem to_point {K : SSet.{0}} (a b : K ⟶ Δ[0]) : a = b :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext a b

theorem at_point (p : Pasting.Map E S) (x : S.obj 0) :
    IsPullback (arrow (Pasting.Arc.fibre p x).incl) (forget _) (arrow p) (point x) := by
  apply IsPullback.mk'
  · apply SSet.hom_ext
    intro n
    exact ConcreteCategory.hom_ext _ _ fun y => y.property
  · intro T f g e _
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro y
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app e n) y
    exact Subtype.ext eq
  intro T f g e
  let h : T ⟶ diagram (Pasting.Arc.fibre p x).toSimp :=
    { app := fun n => ↾fun y =>
        ⟨f.app n y,by
          have eq := ConcreteCategory.congr_hom (NatTrans.congr_app e n) y
          exact eq⟩
      naturality := fun _ _ u => ConcreteCategory.hom_ext _ _ fun t =>
        Subtype.ext (ConcreteCategory.congr_hom (f.naturality u) t) }
  exact ⟨h,SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl,to_point _ _⟩

end Sections
end
end WeakUnits.Geometry.KanQuillen
