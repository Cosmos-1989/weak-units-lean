module
public import WeakUnits.EnrichedRawComposites

@[expose] public section

/-! # Multiplicativity after realization is a single natural homotopy before choosing units -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
open Selection (on_point)
variable {A B C : Category n} {x y z : A.O}
open Actions (Class rep mult identity valueAt)
variable {M : Model n}
namespace Multiplicative
open Globular.Products (onArrows)
open Actions (multiply)
variable (F : Multiplicative A B)
theorem diagram {K L M P Q R : Pre (theta n)} (r : Transform K L)
    (s : Transform P Q) (i : Transform K P) (j : Transform L Q) (k : Transform M R)
    (a : Transform K M) (b : Transform P R) (f : Transform L M) (g : Transform Q R)
    (e : Pointwise r) (v : InjectiveFibrant R) (u : Same (r.thenMap f) a)
    (w : Same (s.thenMap g) b) (l : r.thenMap j = i.thenMap s) (t : a.thenMap k = i.thenMap b) :
    Same (f.thenMap k) (j.thenMap g) := by
  apply (Entire.into_equiv (f := r) e v).one
  change Same ((r.thenMap f).thenMap k) ((r.thenMap j).thenMap g)
  rw [l]
  refine (u.post k).trans ?_
  rw [t]
  exact w.symm.pre i

theorem natural (x y z : A.O) :
    Theta.Direct.Interval ((multiply A.op x y z).thenMap (F.arr x z).send)
      ((together (F.arr x y).send (F.arr y z).send).thenMap
        (multiply B.op (F.obj x) (F.obj y) (F.obj z))) :=
  Theta.Direct.Interval.of_related (Realization.complete _).fibrant.injective
    (diagram (Actions.projections (A.hom x y) (A.hom y z))
      (Actions.projections (B.hom (F.obj x) (F.obj y)) (B.hom (F.obj y) (F.obj z)))
      (onArrows (F.arr x y) (F.arr y z)).send (together (F.arr x y).send (F.arr y z).send)
      (F.arr x z).send (A.op.mul x y z).send (B.op.mul (F.obj x) (F.obj y) (F.obj z)).send
      (multiply A.op x y z) (multiply B.op (F.obj x) (F.obj y) (F.obj z))
      (product_equiv _ _) (Realization.complete _).fibrant.injective (Actions.recovers A.op x y z)
      (Actions.recovers B.op (F.obj x) (F.obj y) (F.obj z))
      (pullback _ _) (F.square x y z))

end Multiplicative
end
end WeakUnits.Cells.Native.Enrichment
