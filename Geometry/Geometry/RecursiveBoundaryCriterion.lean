module
public import Geometry.RecursiveFibreTest

@[expose] public section

/-! # A Dwyer–Kan criterion using sets only, for every complete truncated multisimplicial space -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForRecursiveBoundaryCriterion : ModelCategory SSet.{0} := KanQuillen.model
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open MarkedCompletion
open Presented (fibrantDiagrams)
namespace Detection
variable {I : Theta.Cat} {U V : Full (delta I)}
variable (Y : Full (delta I)) (m : ℕ) (a : (Shape I)ᵒᵖ)

open Theta.Positive.Rect.Multi (Fold Onto TopHoms truncated_iff)
open Index (onFibre onDerived)
variable {n : ℕ} {X Z : Full (product (n+1))} (p : X ⟶ Z)

theorem fold {l : ℕ} {F : Full (product l)} (h : iterated l F) : Fold l (read F) :=
  ((Theta.Positive.Rect.Multi.truncated_iff _).mp (((iterated_description l).objects _).mp h)).1

theorem method (b : Method) (h : Fibrant X) (k : Fibrant Z) :
    Homs p ↔ ∀ z : Pair X, pointwise (product n) (action p b z) := by
  cases b
  · exact forall_congr' fun z =>
      Index.derived_weak_iff (mapped (I := product n) p z) h k
  exact Iff.rfl

theorem criterion (b : Method) {l : ℕ} {F G : Full (product l)}
    (u : F ⟶ G) (h : iterated l F) (k : iterated l G) :
    pointwise _ u ↔ Recursive b l u := by
  induction l with
  | zero => exact base u b h k
  | succ d ih =>
    refine (dk u (fold h) (fold k)).trans (and_congr (hits (u.app (objects d))).symm ?_)
    refine (method u b ((iterated_description _).fibrant h)
      ((iterated_description _).fibrant k)).trans ?_
    exact forall_congr' fun z => ih (action u b z) (lower b h z) (lower b k (image u z))

theorem agreement {l : ℕ} {F G : Full (product l)}
    (u : F ⟶ G) (h : iterated l F) (k : iterated l G) :
    Recursive .strict l u ↔ Recursive .derived l u :=
  (criterion .strict u h k).symm.trans (criterion .derived u h k)

end Detection
end
end WeakUnits.Geometry.Sites.InnerTuples
