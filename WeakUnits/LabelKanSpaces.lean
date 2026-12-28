module
public import WeakUnits.CoveredSubspaces
public import WeakUnits.SmallVerticalKan
public import WeakUnits.KanMappingSpaces
public import WeakUnits.EndKan

@[expose] public section

/-! # Fibrancy of the marked coherent mapping complexes -/

namespace WeakUnits.Rezk.Kan.Enriched.Labels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Pasting (KanObject)
open Basis (kan_space)
noncomputable section
variable {C : Cat} {W : Wide C} {P : Positive.Space W} {D : Collapses C}
    {Y : Pre C} {n : Nat} {T : Pre (theta n)}

theorem coherent_kan (A : Marking D P) (h : ∀ x, KanObject (Y.obj x)) :
    KanObject (A.coherent Y).toSimp :=
  Pasting.ComponentsOf.kan (A.coherent_closed Y)
    (Bar.Bifunctor.kan (E := Ran.mapping P (Positive.restrict W Y))
      (fun a _ => Pasting.Functions.object (h a)))

variable {Q : Positive.Space (site n)} (A : Marking (Disks.globes n) Q)
  (k : Outer.CompleteSegal T)

include k

theorem valid_kan : Fibrant (asSpace (A.valid T).toSimp) :=
  kan_space (A.kan ((Forms.thetaForms n).restrict_fibrant k.fibrant.injective))

theorem positive_kan : Fibrant (asSpace (A.coherent T).toSimp) :=
  kan_space (coherent_kan A (object_kan k.fibrant.injective))

theorem pure_kan : Fibrant (asSpace (PureSite.marked A T).toSimp) :=
  kan_space (coherent_kan (Y := T.pull (PureSite.incl n).toFun) (PureSite.marking A)
    (fun _ => object_kan k.fibrant.injective _))

theorem rect_kan : Fibrant (asSpace (Disks.rectDerived A T).toSimp) :=
  kan_space (coherent_kan (Y := T.pull (Rect.rho n).toFun) (Disks.rectMarks A)
    (fun _ => object_kan k.fibrant.injective _))

theorem covered_kan (U : Cells.Native.Globular n) :
    Fibrant (Select.part (boundary U k)).obj :=
  Closed.fibrant (V := Select.part (boundary U k)) (Select.closed _) (rect_kan _ k)

end
end WeakUnits.Rezk.Kan.Enriched.Labels
