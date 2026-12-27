module
public import WeakUnits.RecognizedIdentities
public import WeakUnits.FiniteTowerRecursion

@[expose] public section

/-! # Recovering the canonical hom comparison from a labelling

An equivalence realizing the entire labelling identifies the homs
over the original names. The inner labellings represent the same
homs, with exactly the prescribed boundary values.
-/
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

open Labels (atObj inclusion inclusion_agrees realizedRoom)
open Outer.DK (sends onHomAt specified)
open Realization (realize insert Pointwise)
variable {U : FamilyOf (n := n+1) (extend h N)} (b : A.Ends)
    {f : Transform (realize (U b.wall)) (T b.wall)}
    (e : (insert (U b.wall)).seq (Positive.arrow (site (n+1)) f) = p b.wall)

include e in
theorem vertices (x : A.X b.wall) :
    sends (C := theta n) f (atObj U x) = point (p b.wall) x :=
  congrArg (fun g : Mor ((extend h N).space b.wall) (restrict (site (n+1)) (T b.wall)) =>
    (Mor.val g (theta (n+1)).pt).app (m := 0) (String.point N x)) e

def homMap (e : (insert (U b.wall)).seq (Positive.arrow (site (n+1)) f) = p b.wall) :
    Transform (realizedRoom U b) (room b (p b.wall)) :=
  onHomAt f (vertices p b e b.src) (vertices p b e b.tgt)

theorem hom_square :
    (insert (down U b)).seq
      (Positive.arrow (site n) ((inclusion U b).thenMap (homMap p b e))) = individual p b := by
  refine (congrArg (fun g => Mor.seq g (Positive.arrow (site n) (homMap p b e)))
    (inclusion_agrees U b)).trans ?_
  apply Mor.ext
  intro t m v
  exact Subtype.ext (congrArg (fun g => (Mor.val g (susp t)).app (m := m)
    (String.bead (N := N) (b := b) (x := t) v)) e)

theorem correct (k : ∀ a, CompleteSegal (T a))
    (z : Assembly.stable (down U) (individual p)) (s : Assembly.stable U p) : Correct U := by
  intro b
  obtain ⟨f,w,r,_⟩ := ((Assembly.realizes U _ s k).1 b.wall).2
  have t : Pointwise (homMap p b r) :=
    (specified f (vertices p b r b.src) (vertices p b r b.tgt)).mp
      (((Outer.DK.criterion f (Realization.complete _) (k _)).mp w).2 _ _)
  have c := Assembly.once _ _ z b
  have l := (Realization.pointwise_iff _ (hom_complete p k b) c.choose
    (hom_square p b r)).mpr c.choose_spec
  exact fun v => Pasting.HEquiv.cancel_right (t v) (l v)

end
end WeakUnits.Cells.Native.Recognition
