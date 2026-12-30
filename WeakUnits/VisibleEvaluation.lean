module
public import WeakUnits.VisibleImages

@[expose] public section

/-! # Component transport for all images, with no restriction on the theta operator -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff HEquiv)
variable {n : Nat} {P : Space (site n)} {X Z : Pre (theta n)}
    {A : Marking (Disks.globes n) P} {q : Mor P (restrict (site n) X)}
def sample (Z : Pre (theta n)) {x : (theta n).Obj} (v : (P.obj x).obj 0) :
    Pasting.Map (P.maps (restrict (site n) Z)) (Z.obj x) where
  app p := (p.val x).app ((P.obj x).constant v _,Pasting.Arrow.ident _)
  natural := by
    intro m k u p
    exact (congrArg (fun z => (p.val x).app (m := m) (z,u))
      ((P.obj x).constant_natural v u).symm).trans
        ((p.val x).natural u ((P.obj x).constant v k,Pasting.Arrow.ident k))

theorem keeps_of_factor {r : (P.maps (restrict (site n) Z)).obj 0}
    (b : (X.maps Z).obj 0)
    (e : (P.maps (restrict (site n) Z)).cls ((Realization.pre q Z).app b) =
      (P.maps (restrict (site n) Z)).cls r) : Keeps q r := by
  intro x y f v m
  obtain ⟨t,p⟩ := m
  let g := Transform.forget b
  have i : (Z.obj x).cls ((g.val x).app ((q.val x).app v)) =
      (Z.obj x).cls ((r.val x).app (v,Pasting.Arrow.ident 0)) := by
    have a := congrArg (sample (P := P) Z v).components e
    change (Z.obj x).cls ((b.val x).app
      ((q.val x).app ((P.obj x).constant v 0),Pasting.Arrow.ident 0)) =
      (Z.obj x).cls ((r.val x).app ((P.obj x).constant v 0,Pasting.Arrow.ident 0)) at a
    rw [Pasting.Simp.constant_zero] at a
    have e₀ : Pasting.Arrow.drop 0 = Pasting.Arrow.ident 0 := by
      apply Pasting.Arrow.ext
      intro j w
      exact (Nat.eq_zero_of_le_zero w).symm
    exact (congrArg (fun t => (Z.obj x).cls ((b.val x).app ((q.val x).app v,t))) e₀).trans a
  refine ⟨(g.val y).app t,connectedBy_iff.mpr ?_⟩
  rw [← g.natural]
  exact (congrArg (g.val x).components (connectedBy_iff.mp p)).trans i

end
end WeakUnits.Cells.Native.Recognition.Visible
