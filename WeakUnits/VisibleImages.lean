module
public import WeakUnits.TestedRealization

@[expose] public section

/-! # Preservation of component images of arbitrary theta operators -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff HEquiv)
variable {n : Nat} {P : Space (site n)} {X Z : Pre (theta n)}
    {A : Marking (Disks.globes n) P} {q : Mor P (restrict (site n) X)}
def InImage {x y : (theta n).Obj} (Z : Pre (theta n)) (f : (theta n).hom x y)
    (t : (Z.obj x).obj 0) :=
  ∃ z, ConnectedBy (Z.obj x) ((Z.act f).app z) t

/-- No prior choice of marked cells is needed in this test. -/
def Keeps (q : Mor P (restrict (site n) X))
    (r : (P.maps (restrict (site n) Z)).obj 0) :=
  ∀ {x y} (f : (theta n).hom x y) (v : (P.obj x).obj 0),
    InImage X f ((q.val x).app v) →
    InImage Z f ((r.val x).app (v,Pasting.Arrow.ident 0))

theorem image_iff {x y : (theta n).Obj} {f : (theta n).hom x y} {t} :
    InImage Z f t ↔ (Z.act f).saturation.has t := by
  rw [Pasting.ComponentsOf.image_zero]
  exact exists_congr fun _ => connectedBy_iff

theorem valid_of_keeps (m : (A.valid X).has q.plain)
    {r : (P.maps (restrict (site n) Z)).obj 0} (e : Keeps q r) : (A.valid Z).has r := by
  intro i v h
  have b := m i v h
  change (X.act ((Disks.globes n).arrow i)).saturation.has
    ((q.val _).app ((P.obj _).constant v 0)) at b
  change (Z.act ((Disks.globes n).arrow i)).saturation.has
    ((r.val _).app ((P.obj _).constant v 0,Pasting.Arrow.ident 0))
  rw [Pasting.Simp.constant_zero] at b ⊢
  exact image_iff.mp (e _ v (image_iff.mpr b))

end
end WeakUnits.Cells.Native.Recognition.Visible
