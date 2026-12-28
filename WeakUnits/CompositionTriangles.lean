module
public import WeakUnits.HomComposition

@[expose] public section

/-! # The triangle of realized composition and its three exact edge formulas -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

open Labels.Arrays (pairAt)
open Selector (liftPair)
open Pasting (HEquiv)
variable (r : U.Recursive) (c : Closed h U.marks a) (x y z : A.X a)

def triangle (v : U.Recursive) (i j k : A.X a) :=
  (send (nervePair (homs i j) (homs j k) v v ())).thenMap
    (send (liftPair (A := U.marks) (q := pairAt A a) i j k
      (Marking.Hom.unit _) (Marking.Hom.unit _)))

theorem triangle_fst :
    (triangle r x y z).thenMap ((table h c).fst x y z) =
      Strict.Marked.action (first_marked (homs x y) (homs y z) r r) () := by
  have b := Selector.lift_fst (x := x) (y := y) (z := z) (table h c)
    (Marking.Hom.unit _) (Marking.Hom.unit _)
  rw [Realization.send_unit] at b
  let p := nervePair (homs x y) (homs y z) r r ()
  refine (congrArg (fun m => (send p).thenMap m) b).trans ?_
  exact (Realization.send_comp p (Selector.first _ _)).symm

theorem triangle_snd :
    (triangle r x y z).thenMap ((table h c).snd x y z) =
      Strict.Marked.action (second_marked (homs x y) (homs y z) r r) () := by
  have b := Selector.lift_snd (x := x) (y := y) (z := z) (table h c)
    (Marking.Hom.unit _) (Marking.Hom.unit _)
  rw [Realization.send_unit] at b
  let p := nervePair (homs x y) (homs y z) r r ()
  refine (congrArg (fun m => (send p).thenMap m) b).trans ?_
  exact (Realization.send_comp p (Selector.second _ _)).symm

theorem triangle_out :
    (triangle r x y z).thenMap ((table h c).out x y z) =
      Strict.Marked.action ((closed_iff r).mp c x y z) () := by
  refine Eq.trans ?_ (congrArg send (comp_pair r c x y z)).symm
  let p := nervePair (homs x y) (homs y z) r r ()
  refine Eq.trans ?_ (Realization.send_comp p _).symm
  exact congrArg (fun m => (send p).thenMap m)
    (Selector.lift_out (x := x) (y := y) (z := z) (table h c)
      (Marking.Hom.unit _) (Marking.Hom.unit _))

theorem triangle_equiv (c : Closed h U.marks a) :
    Pointwise (triangle r x y z) := by
  intro t
  apply HEquiv.cancel_right ((table h c).binary r.products x y z t)
  have p := congrArg (fun v => Transform.val v t) (triangle_fst r c x y z)
  have q := congrArg (fun v => Transform.val v t) (triangle_snd r c x y z)
  exact (congrArg (fun v => HEquiv v) (congr (congrArg Pasting.Coordinates.joint p) q)).mpr
    (realization (homs x y) (homs y z) r r () t)

end
end WeakUnits.Cells.Native.Tower.Tensor
