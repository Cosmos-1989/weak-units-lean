module
public import Geometry.StrictRowSpine

@[expose] public section

/-! # Every outer level is the limit of its composable-string spine in the strict source -/
namespace WeakUnits.Geometry.GlobularRows.Spine
open CategoryTheory Opposite Limits Sites Theta Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion.Rows (OuterIndex)
open ModelFor.Horizontal (atLevel alongFace)
open Cells.Native.Globular (Arrow)
open Unital.Blocks (pick)
open Unital.Extension.Pin (unitStep)
open Tamsamani.Transfer (spineEdge)
open Multi.Iteration (line)
noncomputable section
variable {n m : ℕ} {X : Source (n+1)}
variable (S : Strings X m)

abbrev v (i : Fin (m+1)) : Arrow S.pt.val (atLevel X.val 0) := vertex S i
abbrev e (i : Fin m) : Arrow S.pt.val (atLevel X.val 1) := edge S i
theorem left (i : Fin m) :
    (e S i).seq (alongFace X.val (pick (0 : Fin 2))) = v S i.castSucc :=
  incidence S i 0
theorem right (i : Fin m) :
    (e S i).seq (alongFace X.val (pick (1 : Fin 2))) = v S i.succ :=
  incidence S i 1

def lift : S.pt ⟶ level X m :=
  ModelFor.Spine.strict (v S) (e S) (left S) (right S)

theorem factors (i : (line m).L) : lift S ≫ (cone X m).ι i = S.ι i := by
  cases i with
  | inl j => exact ModelFor.Spine.restrict_vertex (v S) (e S) (left S) (right S) j
  | inr j => exact ModelFor.Spine.restrict_edge (v S) (e S) (left S) (right S) j

theorem unique (p : S.pt ⟶ level X m) (b : ∀ i, p ≫ (cone X m).ι i = S.ι i) :
    p = lift S :=
  ModelFor.Spine.universal (v S) (e S) (left S) (right S) p
    (fun i => b (.inl i)) (fun i => b (.inr i))

def segal (X : Source (n+1)) (m : ℕ) : IsLimit (cone X m) :=
  Multifork.IsLimit.mk _ lift factors unique

end
end WeakUnits.Geometry.GlobularRows.Spine
