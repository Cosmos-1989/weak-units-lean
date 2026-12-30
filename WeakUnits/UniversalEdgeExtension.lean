module
public import WeakUnits.UniversalHeights

@[expose] public section

/-! # Comparison on an arbitrary free nonunital one-dimensional source -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily)
namespace Adjoin
open Assignment Canonical
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out) (Z : Adjoin at₃ Y.out)
open Cells.Plane.Comparison
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} {C : Fin 2 → Four.{0}}
    (b : ∀ j, AtThree.FullLabels (C j) R)

variable (k : InjectiveFibrant R)

include k in
theorem paths (a : ∀ j, StrictMap X.out (C j))
    (h : (letters₁ X.E).Comparison (ends₁ b (precompose X.pathIso a))) :
    Families (X.base X.edges_atomic) (X.up₁ R) (Extension.endpoints b a) := by
  refine via_model (letters₁ X.E) (X.pathIso.nerve at₁.hi) _ _
    (core_image _ (letters₁ X.E).atomic X.match_edges) k h ?_
  intro j
  refine composite_end at₁.hi X.pathIso (D := Presents.lower₁ R) (fun i => lab₁ (b i)) a
    (X.up₁ R) j _ ?_
  unfold up₁
  erw [Domains.total_seq, Domains.total_seq]
  exact (congrArg (fun t => (move₃ R (P := X.out) X.edge_void₄).total.to.app
      ((move₂ R (P := X.out) X.edge_void₃).total.to.app t))
      (track₁ (b j) (a j) X.edge_void₂)).trans
    ((congrArg (move₃ R (P := X.out) X.edge_void₄).total.to.app
      (track₂ (b j) (a j) X.edge_void₃)).trans (track₃ (b j) (a j) X.edge_void₄))

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
