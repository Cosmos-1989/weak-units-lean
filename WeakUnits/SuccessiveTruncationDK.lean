module
public import WeakUnits.SuccessiveOrdinaryFunctor
public import WeakUnits.AdjointPair

@[expose] public section

/-! # DK recognition using precisely the components and maps of the assigned hom realizations -/
namespace WeakUnits.Cells.Native.Enrichment.SuccessiveActions
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow Display)
open Cells.Native.Globular.Products (binary first second)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry)
open Realization (Pointwise)
open RealizedProduct (Same Inverse together)
open Pasting (HEquiv)
noncomputable section
variable {n : Nat} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {X Y Z : Model n}
variable {A B C : Category n} (F : Functor A B) {x y z : A.O}
theorem is_identity (p : Vertex (A.hom x x)) :
    rep P p = (truncation h A).one x ↔ Test h A.op p :=
  ((equal P p (A.units x).choose).trans (Actions.is_identity (A := A) (x := x) p)).trans
    (weak_iff h A.op p).symm

theorem iso_iff (x y : A.O) :
    Nonempty (Ordinary.Iso (truncation h A) x y) ↔
      Nonempty (Ordinary.Iso (Actions.truncation A) x y) := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨q,_⟩ := (equivalence h A).1.lift_iso (x := x) (y := y) p
    exact ⟨q⟩
  exact fun ⟨p⟩ => ⟨p.map (changeFunctor h A)⟩

theorem essential :
    Ordinary.EssentiallySurjective (onCategory h F) ↔
      Ordinary.EssentiallySurjective (Actions.onCategory F) :=
  forall_congr' fun y => exists_congr fun x => iso_iff h (A := B) y (F.obj x)

theorem definition_7_1 :
    F.DK ↔ Ordinary.EssentiallySurjective (onCategory h F) ∧
      ∀ x y, Pointwise (entry M (F.arr x y)) :=
  (Actions.definition_7_1 F).trans (and_congr (essential h F).symm
    (forall_congr' fun x => forall_congr' fun y =>
      (F.arr x y).criterion.trans (Globular.Realized.ByLabels.detect M h (F.arr x y)).symm))

theorem detects :
    F.DK ↔ Ordinary.Equivalence (onCategory h F) ∧ ∀ x y, Pointwise (entry M (F.arr x y)) := by
  rw [definition_7_1 h]
  exact ⟨fun ⟨e,q⟩ => ⟨⟨fun x y => Globular.Ground.bijective (q x y (theta n).pt),e⟩,q⟩,
    fun e => ⟨e.1.2,e.2⟩⟩

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
