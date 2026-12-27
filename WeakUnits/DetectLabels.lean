module
public import WeakUnits.DetectTransfer
public import WeakUnits.ClassifiedStart

@[expose] public section

/-! # Detecting the equivalence relation in every iterated hom object -/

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

open Strings Collapse.Wreath Fibres
open Cells.Native.Labels (FamilyOf down inclusion inclusion_agrees realizedRoom Correct entry)
open Native.String (bead point)
open Realization (realize insert)
variable {B : Type} {d : Nat} {S : Signature B d} {a : B}

variable {M : System S (site n)} {x : (theta n).Obj}

structure DiskRelation (R : I → I → Prop) (D : FamilyOf M) (a : B) (r : Disks.Pair n)
    (e : Bool → (M.atShape r.low).X a) (l : I → (M.atShape r.high).X a) : Prop where
  parallel : Parallel (realize (D a)) (z := r.low) (fun i => name D a r.low (e i))
  detected : detectPair R r.faces (realize (D a)) (fun i => name D a r.low (e i))
    (fun j => name D a r.high (l j))

theorem DiskRelation.pure {D : FamilyOf M} {r : Disks.Pair n}
    {e : Bool → (M.atShape r.low).X a} {l : I → (M.atShape r.high).X a}
    (c : DiskRelation R D a r e l) {Z : Pre (siteCat n)} (u : Presents (realize (D a)) Z) :
    detectPair R (Fold.sides r) Z (fun i => (u.compare.val (Fold.small r)).app (name D a r.low (e i)))
      (fun j => (u.compare.val (Fold.large r)).app (name D a r.high (l j))) :=
  restrict_relation r u (Realization.complete _).fibrant.injective c.parallel.agrees c.detected

variable {A : Layer S} {N : System A.next (site n)} {h : d < 4}
    {F : FamilyOf (n := n+1) (Native.extend h N)} {b : A.Ends}

theorem grow_relation (c : Correct F) {r : Disks.Pair n} {e : Bool → (N.atShape r.low).X b}
    {l : I → (N.atShape r.high).X b} (t : DiskRelation R (down F) b r e l) :
    DiskRelation R F b.wall (Disks.step r) (fun i => bead (N := N) (e i))
      (fun i => bead (N := N) (l i)) := by
  have k := transfer_relation (Disks.point n) r.isHigh (inclusion F b)
    (Realization.complete _).fibrant.injective
    (Native.Labels.complete b (insert (F b.wall)) (Realization.complete _)).fibrant.injective (c b)
    t.parallel.agrees t.detected
  have p := (t.parallel.map (inclusion F b)).suspend
  have q := raise_relation r _ k
  have j := funext fun i => computes F b r.low (e i)
  have g := funext fun i => computes F b r.high (l i)
  rw [j] at p
  rw [j,g] at q
  exact ⟨p,q⟩

theorem start_relation (c : Correct F) {l : I → (N.atShape (theta n).pt).X b}
    (t : ∀ i j, R i j ↔ ((realize (down F b)).obj (theta n).pt).cls (name (down F) b _ (l i)) =
      ((realize (down F b)).obj (theta n).pt).cls (name (down F) b _ (l j))) :
    DiskRelation R F b.wall (Disks.start n) (fun i => point N (wall b i))
      (fun i => bead (N := N) (x := (theta n).pt) (l i)) := by
  exact ⟨.point _,Detects.of_map ((c b (theta n).pt).comp
    (HEquiv.of_iso (bottom (realize (F b.wall)) (Native.Labels.atObj F b.src)
      (Native.Labels.atObj F b.tgt)))) (u := fun i => name (down F) b _ (l i))
    t (fun i => computes F b _ _)⟩

end Classified

end
end WeakUnits.Theta.Indexed
