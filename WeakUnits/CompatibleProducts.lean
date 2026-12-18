module
public import WeakUnits.PairedProducts

@[expose] public section

/-! # From relative paths in a labelled family to compatible units of the strict operations -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

variable {D : Disks.Pair n} {Z : Pasting.Simp} {E : Boundary (restrict (site n).step X) Z}

def atUnit (s : Cells.Hom L x x) :
    Couple (M.select G h) (Disks.start n) a where
  base := M.val x
  cell := (N.val s).val
  bot := M.point G h _
  top := M.suspend G h (p := x) (q := x) _ (w s)
  same u := by
    cases u
    · exact (N.val s).property.1
    exact (N.val s).property.2

variable {hi : i.val = d} {R : Parallel L} {o : M.Full G h N p w E}
    (k : Outer.Regular E) (u : (M.compare G h N p w E hi o).Detects R)

include k u in
theorem atUnit_iff (s : Cells.Hom L x x) :
    (M.atUnit G h N w s).Moves p ↔ Acts L i hi R s :=
  (Twin.Motion.start k.arrows).trans
    (((M.compare G h N p w E hi o).acts k.binary u _ _).symm)

include k u in
theorem compatible (q : p.Paired) : CompatibleUnits L i hi R := by
  intro j a b c z x y s t v l
  have m := q z (M.atUnit G h N w s) (M.atUnit G h N w t)
    ((M.atUnit_iff G h N p w k u s).mpr v) ((M.atUnit_iff G h N p w k u t).mpr l)
  refine (M.atUnit_iff G h N p w k u _).mp ?_
  refine Couple.congr m (M.mul z x y).symm ?_
  let b := Layer.Join.low z x x y y
  exact ((F.graph (x := (theta n).pt) (M.face.joint b) (N.val s) (N.val t)).1 z).symm.trans
    (congrArg Subtype.val (N.mul b s t)).symm

end Mark
end
end Family
end WeakUnits.Cells
