module
public import WeakUnits.LabelledArrowClasses

@[expose] public section

/-! # Relative paths to identities are exactly the canonical marks -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {N : System A.next (site n)} {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {x y z : A.X a}
open Labels.Joint (individual edge)

open Slice Outer.Action
open Labels.Joint (triangle)
variable {D : FamilyOf N} (c : ∀ a, CompleteSegal (T a))
    (r : Assembly.stable D (individual p))

include c r

theorem outer (a) (t : String N a (susp (theta n).pt)) :
    (Tower.lift h D a).has (0 : Fin (n+1)) t ↔ Fixed (Disks.start n) (p a) t := by
  have k : Pasting.KanFibration (Outer.edgeBase (C := theta n) (W := site n)
      (X := T a) (Boundary.closed (site (n+1)) _)) := Boundary.Good.endpoints (S := Support.thetaSystem n)
    (Boundary.good (c a).fibrant (site (n+1))) (theta n).pt
  constructor
  · rintro ⟨x,v,u,rfl⟩
    refine ⟨String.point N x,?_,(Twin.Motion.start k).mpr ((is_unit p c r v).mp u)⟩
    intro j
    cases j
    · exact String.source h v
    exact String.target h v
  obtain ⟨x,y,v,rfl⟩ := String.as_bead (N := N) (x := (theta n).pt) t
  rintro ⟨b,s,m⟩
  have l := (String.source h v).symm.trans (s false)
  have z := (String.target h v).symm.trans (s true)
  obtain rfl : x = y := congrArg (fun q : String N a (pt (theta n)) => q.node 0 (Nat.zero_le _))
    (l.trans z.symm)
  subst b
  exact ⟨x,v,(is_unit p c r v).mpr ((Twin.Motion.start k).mp m),rfl⟩

theorem step_detects (s : Detects (individual p) D) : Detects p (Tower.lift h D) := by
  intro a i
  exact Fin.cases (outer p c r a) (deeper p D s a) i

theorem represents : Labels.Joint.Represents p (Tower.lift h D) := by
  intro a x
  obtain ⟨v,e⟩ := (compare p c r a).find (a := ()) x
  have u := (is_unit p c r (a := a) (x := x) v).mpr e
  exact ⟨v,⟨x,v,u,rfl⟩,Family.Mark.unitPath_of_same (E := Boundary.closed (site (n+1)) (T a))
    (Boundary.Good.endpoints (S := Support.thetaSystem n)
      (Boundary.good (c a).fibrant (site (n+1))) (theta n).pt) e⟩

theorem step_stable (s : Detects (individual p) D) (z : Labels.Joint.Dense p) :
    Assembly.stable (Tower.lift h D) p :=
  Labels.Joint.step p c (valid _ _ (step_detects p c r s)) z (represents p c r) r

end
end WeakUnits.Cells.Native.Recognition
