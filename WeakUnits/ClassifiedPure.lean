module
public import WeakUnits.ClassifiedTransfer

@[expose] public section

/-! # Restriction and injective replacement preserve named fibre components -/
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

variable (d : Disks.Pair n) {X : Pre (theta n)} {Z : Pre (siteCat n)}
    {e : Bool → (X.obj d.low).obj 0} {v : I → (X.obj d.high).obj 0}

open Augmented.Wall (probes change takePure)
open Strings Collapse Rect
open Fold (small large skin sides)
variable (u : Presents X Z)

abbrev high : Augmented.Shape (region n) := ⟨d.high,pure_globe n _ d.isHigh⟩

abbrev changeRim : Map (space ((Support.thetaSystem n).proper d.high) X) (space (skin d) Z) :=
  change (closed n) (Disks.point n) (pure_globe n) (high d) d.isHigh u.compare

theorem changeRim_side (b : (space ((Support.thetaSystem n).proper d.high) X).obj 0) (i) :
    ((changeRim d u).app b).val _ (side (sides d) i) =
      (u.compare.val (small d)).app (b.val _ (side d.faces i)) := by
  let t := (((Augmented.Wall.ordinary (Disks.point n) d.isHigh X).to.thenMap
    ((Augmented.track (closed n) (Disks.point n) (pure_globe n) u.compare).out
      (probes (Disks.point n) d.high))).app b)
  refine ((takePure (closed n) (Disks.point n) (pure_globe n) (high d) d.isHigh t).read
    (Fold.face d i) (sides d |>.embedded i) (side (sides d) i)).trans ?_
  exact congrArg (u.compare.val (small d)).app ((X.obj d.low).ident _)

theorem restrict (k : InjectiveFibrant X) (p : Agrees (Support.thetaSystem n) X e)
    (c : onPair s d.faces X e v) :
    onPair s (sides d) Z (fun i => (u.compare.val (small d)).app (e i))
      (fun j => (u.compare.val (large d)).app (v j)) := by
  obtain ⟨b,a⟩ := boundary d.faces p
  have h (i) : ((changeRim d u).app b).val _ (side (sides d) i) =
      (u.compare.val (small d)).app (e i) :=
    (changeRim_side d u b i).trans (congrArg (u.compare.val (small d)).app (a i))
  apply (onPair_iff (sides d) h).mpr
  exact ((onPair_iff d.faces a).mp c).send
    (Pasting.Over.equiv (f := u.compare.val (large d)) (g := changeRim d u) _ _
      (Augmented.Wall.square (closed n) (Disks.point n) (pure_globe n) (high d) d.isHigh u.compare)
      rfl (evaluate_fib k _) (evaluate_fib u.fibrant _) (space_kan k _) (space_kan u.fibrant _)
      (u.equivalence (high d)) (Augmented.Wall.equiv (closed n) (Disks.point n) (pure_globe n)
        (high d) d.isHigh u.compare k u.fibrant u.equivalence)) (fun _ => rfl)

end Classified

end
end WeakUnits.Theta.Indexed
