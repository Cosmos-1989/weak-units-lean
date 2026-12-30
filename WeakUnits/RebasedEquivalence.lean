module
public import WeakUnits.RebasedValues

@[expose] public section

/-! # Equivalence of generating two-cells over the original fixed boundaries -/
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
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)
open Cells.Plane.Comparison
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
open Pasting.Arc (atEnd Joins)

theorem related_of_total {w v : P.one.Ends} {x y : P.two.X w} {s t : P.two.X v}
    (e : (⟨w,x⟩ : Total P.two) = ⟨v,s⟩)
    (f : (⟨w,y⟩ : Total P.two) = ⟨v,t⟩)
    (h : P.rel2 v s t) : P.rel2 w x y := by
  cases e
  have g : y = t := eq_of_heq (Sigma.mk.inj f).2
  exact g.symm ▸ h

theorem read_equivalence (a : StrictMap Y.out P) (t : Y.NewValues a)
    (h : Y.EquivalentValues a t) :
    Changes.Related (readPlane X Y a) (readValues X Y a t) := by
  rintro w ⟨i,rfl⟩
  exact related_of_total (P := P) (read_face X Y a i) ((reindexed X Y a t).eval_val i) (h i)

/-- Keeping every value fixes the entire strict map, including composites. -/
theorem untouched {S : Four.{0}} (D : Adjoin at₂ S) (a : StrictMap D.out P) :
    D.replaceFaces a (fun i => a.two.val _ (D.attach.val i).2) = a := by
  symm
  exact (D.replacement_unique _ _ _).mpr (Assignment.ext rfl fun _ => rfl)

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
