module
public import Geometry.MarkedNaturality

@[expose] public section

/-! # The natural comparison of topological marked mapping spaces -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

namespace MarkedSpace
open Disks (globes rectMarks rectDerived)
variable {C : Theta.Cat} {W : Wide C} {B : Collapses C} {P : Positive.Space W}
    {n : ℕ}

open Rect (rho)
variable {Q : Positive.Space (site n)} (A : Marking (globes n) Q) (T : Pre (theta n))

theorem IsEquivalence.comp {D E F : Type*}
    [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F]
    {f : C(D,E)} {g : C(E,F)} (b : IsEquivalence g) (a : IsEquivalence f) :
    IsEquivalence (g.comp f) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u.trans v,rfl⟩

/-- In the factorization of the mapping space comparison, each target
is a union of components defined by evaluation on marked vertices. -/
structure Comparison : Prop where
  positive : IsClopen (marked A T)
  onPure : IsClopen (purePart A T)
  onRows : IsClopen (rectangular A T)
  overStrict : Fibrewise.Universal (project A T)
  includeStrict : IsEquivalence (coherent A T)
  pureRestriction : IsEquivalence (restrictPure A T)
  rowRestriction : IsEquivalence (restrictRows A T)
  fromRealization : IsEquivalence ((coherent A T).comp (project A T))
  toPure : IsEquivalence ((restrictPure A T).comp ((coherent A T).comp (project A T)))
  toRectangles : IsEquivalence ((direct A T).comp (project A T))
  factor : (restrictRows A T).comp ((restrictPure A T).comp (coherent A T)) = direct A T

theorem comparison (k : Outer.CompleteSegal T) : Comparison A T := by
  have a := projection_equiv A T k
  have b : IsEquivalence (coherent A T) :=
    via_equiv _ _ _ (PureSite.include_equiv A k.fibrant)
  have c : IsEquivalence (restrictPure A T) :=
    via_equiv _ _ _ (PureSite.down_equiv A k.fibrant)
  have d : IsEquivalence (restrictRows A T) :=
    via_equiv _ _ _ (PureSite.markedRows_equiv A T k.fibrant)
  have e : IsEquivalence (direct A T) :=
    via_equiv _ _ _ (Disks.marked_rect A T k.fibrant)
  exact ⟨marked_clopen _ _,marked_clopen _ _,marked_clopen _ _,universal A T k,b,c,d,
    b.comp a,c.comp (b.comp a),e.comp a,factorization A T⟩

end MarkedSpace

open Cells.Native.Globular

/-- Proposition 7.4 with the derived comparison realized on all three
sites. The last test only involves the induced maps on path components. -/
theorem proposition_7_4 {n : ℕ} (X : Model n) :
    (Rect.Multi.truncated n).contains (X.val.real .unit) ∧
    Rect.Prolong.Tables.ProductCompatible X.val.marks ∧
    (∀ T : Pre (theta n), Outer.CompleteSegal T →
      MarkedSpace.Comparison (X.val.marks .unit) T) ∧
    ∀ {Y : Model n} (p : Arrow X Y),
      (X.val.label .unit).seq (Theta.Positive.arrow (site n) p.send) =
        (p.read.onNerve.mor .unit).seq (Y.val.label .unit) ∧
      (Realization.Pointwise p.send ↔ p.read.DK) ∧
      (p.read.DK ↔ CellsTest.detects p.send) :=
  ⟨(realizes X).1,(realizes X).2.1,fun _ k => MarkedSpace.comparison _ _ k,
    fun p => ⟨p.natural,p.criterion,CellsTest.criterion p⟩⟩

end
end WeakUnits.Geometry
