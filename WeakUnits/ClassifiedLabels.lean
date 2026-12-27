module
public import WeakUnits.ClassifiedSuspension

@[expose] public section

/-! # The relative generator test for the realization of a marked native nerve -/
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
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}
open Strings Collapse.Wreath Fibres
open Cells.Native.Labels (FamilyOf down inclusion inclusion_agrees realizedRoom Correct entry)
open Native.String (bead point)
open Realization (realize insert)
variable {B : Type} {d : Nat} {S : Signature B d} {a : B}

variable {M : System S (site n)} {x : (theta n).Obj}

abbrev name (D : FamilyOf M) (a : B) (x : (theta n).Obj) (t : (M.atShape x).X a) :=
  ((insert (D a)).val x).app (m := 0) t

structure DiskTest (s : Prop) (D : FamilyOf M) (a : B) (r : Disks.Pair n)
    (e : Bool → (M.atShape r.low).X a) (l : I → (M.atShape r.high).X a) : Prop where
  parallel : Parallel (realize (D a)) (z := r.low) (fun i => name D a r.low (e i))
  census : onPair s r.faces (realize (D a)) (fun i => name D a r.low (e i))
    (fun j => name D a r.high (l j))

theorem DiskTest.pure {D : FamilyOf M} {r : Disks.Pair n}
    {e : Bool → (M.atShape r.low).X a} {l : I → (M.atShape r.high).X a}
    (c : DiskTest s D a r e l) {Z : Pre (siteCat n)} (u : Presents (realize (D a)) Z) :
    onPair s (Fold.sides r) Z (fun i => (u.compare.val (Fold.small r)).app (name D a r.low (e i)))
      (fun j => (u.compare.val (Fold.large r)).app (name D a r.high (l j))) :=
  restrict r u (Realization.complete _).fibrant.injective c.parallel.agrees c.census

variable {A : Layer S} {N : System A.next (site n)} {h : d < 4}
    {F : FamilyOf (n := n+1) (Native.extend h N)} {b : A.Ends}

theorem computes (F : FamilyOf (n := n+1) (Native.extend h N)) (b : A.Ends)
    (x : (theta n).Obj) (t : (N.atShape x).X b) :
    (((inclusion F b).val x).app (name (down F) b x t)).val =
      name F b.wall (susp x) (bead (N := N) t) :=
  congrArg (fun q : Mor (N.space b) (Positive.restrict (site n) (realizedRoom F b)) =>
    ((Mor.val q x).app (m := 0) t).val) (inclusion_agrees F b)

theorem grow (c : Correct F) {r : Disks.Pair n} {e : Bool → (N.atShape r.low).X b}
    {l : I → (N.atShape r.high).X b} (t : DiskTest s (down F) b r e l) :
    DiskTest s F b.wall (Disks.step r) (fun i => bead (N := N) (e i))
      (fun i => bead (N := N) (l i)) := by
  have k := transfer (Disks.point n) r.isHigh (inclusion F b)
    (Realization.complete _).fibrant.injective
    (Native.Labels.complete b (insert (F b.wall)) (Realization.complete _)).fibrant.injective (c b)
    t.parallel.agrees t.census
  have p := (t.parallel.map (inclusion F b)).suspend
  have q := raise r _ k
  have j := funext fun i => computes F b r.low (e i)
  have g := funext fun i => computes F b r.high (l i)
  rw [j] at p
  rw [j,g] at q
  exact ⟨p,q⟩

end Classified

end
end WeakUnits.Theta.Indexed
