module
public import WeakUnits.ClassifiedLabels

@[expose] public section

/-! # Objects and the first hom layer, including top-dimensional uniqueness -/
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
variable {A : Layer S} {N : System A.next (site n)} {h : d < 4}
    {F : FamilyOf (n := n+1) (Native.extend h N)} {b : A.Ends}

theorem objects (F : FamilyOf (n := n+1) (Native.extend h N)) (a : B) :
    Lists (K := (realize (F a)).obj (theta (n+1)).pt) False
      (fun x : A.X a => name F a _ (point N x)) :=
  ⟨Native.Labels.dense (F a),fun k => k.elim⟩

theorem last {M : System S (site 0)} (D : FamilyOf M) (a : B) :
    Lists (K := (realize (D a)).obj (theta 0).pt) True
      (fun x : (M.atShape (theta 0).pt).X a => name D a _ x) := by
  have k := Native.Labels.ground_equivalence D a (theta 0).pt
  exact ⟨k.onto,fun _ _ _ e => Pasting.discrete_inj (k.one e)⟩

abbrev wall (b : A.Ends) (i : Bool) := if i then b.tgt else b.src

theorem start (c : Correct F) {l : I → (N.atShape (theta n).pt).X b}
    (t : Lists (K := (realize (down F b)).obj (theta n).pt) s
      (fun i => name (down F) b _ (l i))) :
    DiskTest s F b.wall (Disks.start n) (fun i => point N (wall b i))
      (fun i => bead (N := N) (x := (theta n).pt) (l i)) := by
  have q := (t.send (c b (theta n).pt)).send
    (HEquiv.of_iso (bottom (realize (F b.wall)) (Native.Labels.atObj F b.src)
      (Native.Labels.atObj F b.tgt)))
  exact ⟨.point _,Census.of_lists q (fun i => computes F b _ _)⟩

end Classified

end
end WeakUnits.Theta.Indexed
