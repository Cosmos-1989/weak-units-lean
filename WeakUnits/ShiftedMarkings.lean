module
public import WeakUnits.ShiftedCoverage

@[expose] public section

/-! # Restricting and reflecting all recursive weak-unit marks along a dimension shift -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
open Recognition (Covers recognize Recognized)
open Labels.Joint (individual Dense)
open Tower
theorem fixed {f : Shift S T} {N : System S (site n)} {M : System T (site n)}
    (q : Compare f N M) (a : B) (D : Disks.Pair n) {Z : Pre (theta n)}
    (p : Mor (M.space (f.wall a)) (restrict (site n) Z)) (u : (N.atShape D.high).X a) :
    Recognition.Fixed D ((q.forward a).seq p) u ↔ Recognition.Fixed D p (q.to _ _ u) := by
  have side (j) : q.to D.low a (Recognition.side (M := N) D u j) =
      Recognition.side (M := M) D (q.to _ _ u) j :=
    q.natural (D.faces.face j) _ _
  constructor
  · rintro ⟨s,k,t⟩
    exact ⟨q.to _ _ s,fun j => (side j).symm.trans (congrArg (q.to _ _) (k j)),t⟩
  rintro ⟨s,k,t⟩
  refine ⟨q.inv _ _ s,fun j => q.inj (((side j).trans (k j)).trans (q.right _ _ s).symm),?_⟩
  change Twin.Motion Z _ _ ((p.val D.low).app (q.to _ _ (q.inv _ _ s)))
    ((p.val D.high).app (q.to _ _ u))
  rw [q.right]
  exact t

variable (f : Shift S T) {V : Tower v T n} (b : d+n ≤ w) (r : V.Recursive)

include r in
theorem recognized : Recognized (f.cut V b).obj (labels f b V.label) :=
  recognize (fun a => V.complete (f.wall a)) (fun a => Recognition.truncated r (f.wall a))
    (covers f b (Recognition.canonical r))

include r in
theorem recursive : (f.cut V b).obj.Recursive := (recognized f b r).recursive

include r in
theorem marks (a : B) (i : Fin n)
    (t : ((f.cut V b).obj.system.atShape ((Disks.globes n).upper i)).X a) :
    ((f.cut V b).obj.marks a).has i t ↔
      (V.marks (f.wall a)).has i ((f.cut V b).iso.to _ _ t) :=
  ((recognized f b r).marks a i t).trans
    ((fixed (f.cut V b).iso a (Disks.pair n i) (V.label _) t).trans
      ((recognize V.complete (Recognition.truncated r) (Recognition.canonical r)).marks _ i _).symm)

end
end WeakUnits.Cells.Native.Shift
