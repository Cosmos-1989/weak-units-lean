module
public import Geometry.Transfer
public import WeakUnits.NerveShape

@[expose] public section

/-! # Contractibility and equivalences before Kan replacement -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open MonoidalCategory Pasting
variable {X Y Z : Pasting.Simp} {A B : TopCat.{0}}

open Pasting.Fillers

def pointIso : diagram (Pasting.discrete Unit) ≅ Δ[0] where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := {
    app := fun _ => ↾fun _ => ()
    naturality := by intros; rfl
  }
  hom_inv_id := by ext; rfl
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

theorem point_contractible : ContractibleSpace (space (Pasting.discrete Unit)) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso pointIso)).contractibleSpace

theorem contractible (h : Acyclic (Shape.obj X)) : ContractibleSpace (space X) := by
  have : ContractibleSpace (space (Pasting.discrete Unit)) := point_contractible
  exact (equivalence ((Shape.contractible_iff X).mp h)).contractibleSpace

theorem acyclic_space (h : Acyclic X) : ContractibleSpace (space X) :=
  contractible ((Shape.contractible_iff X).mpr
    (KanTest.of_equiv (HEquiv.of_trivial (f := terminate X) h.trivial)))

open Join.Nerves

abbrev realization (I : CutMaps.Thin) := space (simp I)

def induced_equiv {I J : CutMaps.Thin} {f : CutMaps.Map I J}
    (h : HEquiv (induced f)) :
    ContinuousMap.HomotopyEquiv (realization I) (realization J) :=
  before_replacement (f := Join.Nerves.map f) h

theorem realized_contractible {I : CutMaps.Thin} (h : Acyclic (typeOf I)) :
    ContractibleSpace (realization I) := contractible h

end
end WeakUnits.Geometry
