module
public import WeakUnits.DetectLabels
public import WeakUnits.PureFibreTests

@[expose] public section

/-! # Recognition of all recursive equivalence relations by the canonical label -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {R : I → I → Prop} {n m : Nat}

open Native.String (point)
open Fold (small large)
open AtThree (leg₁ leg₂ leg₃)
open CellLevel
variable {D : Four.{0}} {Z : Pre (siteCat 4)} (k : HomComparison D) (u : Presents (real D) Z)

include k

theorem detects_objects (x y : D.O) :
    StrictMap.rel0 D x y ↔ objectClass (canonicalLabel u) x = objectClass (canonicalLabel u) y := by
  unfold objectClass
  rw [object_eq,object_eq]
  have h := congrFun k.rel₀ PUnit.unit
  rw [← h]
  exact ⟨fun e => congrArg (u.compare.val (small (Disks.pair 4 0))).components e,
    fun e => (u.equivalence ⟨_,Rect.pure_globe 4 _ (Disks.pair 4 0).isLow⟩).one e⟩

theorem detects_arrows (w : (Cells.objects D.O).Ends) :
    Detects (D.rel1 w) (FixedCells.pair (Disks.pair 4 0) Z)
      (objectAt u w.src,objectAt u w.tgt) (fun x : D.one.X w => leg₁ (canonicalLabel u) x) :=
  (start_relation (l := fun x => point (second D) x) k.hom₁
    (fun x y => by rw [← k.rel₁]; rfl)).pure u

theorem detects_planes (w : D.one.Ends) :
    Detects (D.rel2 w) (FixedCells.pair (Disks.pair 4 1) Z)
      (leg₁ (canonicalLabel u) w.src,leg₁ (canonicalLabel u) w.tgt)
      (fun x : D.two.X w => leg₂ (canonicalLabel u) x) :=
  (grow_relation k.hom₁ (start_relation (l := fun x => point (third D) x) k.hom₂
    (fun x y => by rw [← k.rel₂]; rfl))).pure u

theorem detects_cubes (w : D.two.Ends) :
    Detects (D.rel3 w) (FixedCells.pair (Disks.pair 4 2) Z)
      (leg₂ (canonicalLabel u) w.src,leg₂ (canonicalLabel u) w.tgt)
      (fun x : D.three.X w => leg₃ (canonicalLabel u) x) :=
  (grow_relation k.hom₁ (grow_relation k.hom₂ (start_relation (l := fun x => point (FourNerve.last D) x) k.hom₃
    (fun x y => by rw [← k.rel₃]; rfl)))).pure u

end Classified

end
end WeakUnits.Theta.Indexed
