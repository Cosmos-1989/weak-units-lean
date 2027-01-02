module
public import WeakUnits.SuccessiveUnitTest
public import WeakUnits.ConstantFamilies

@[expose] public section

/-! # Translation spans on successive completions

For a strict selector the two composites in Proposition 14.2 represent
the actual translations. Each comparison is one presheaf homotopy.
The weak-unit test can therefore also compare the action and projection
of each span by a homotopy, with no separate idempotence test.
-/
namespace WeakUnits.Cells.Native.Enrichment.SuccessiveActions
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (first second)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry)
open Realization (Pointwise)
open RealizedProduct (Same fixed fixed_post)
open Theta.Direct (Interval)
open J (walking)
open Selection (Hits bindLeft bindRight baseVertex pointlike)
noncomputable section
variable {n : Nat} {X : Model n}

theorem constant_selector {f : Arrow (walking n) X} {p : Vertex X} (k : Hits f p) :
    Same f.send (fixed (Actions.valueAt (walking n)) (point p)) := by
  let a := fixed (X := Actions.valueAt (walking n)) (Actions.valueAt (walking n)) (point (baseVertex n))
  have w : Pointwise a := fun t =>
    Pasting.HEquiv.cancel_right (pointlike n t) (pointlike n t)
  apply (Entire.into_equiv (f := a) w (X.val.complete .unit).fibrant.injective).one
  change Same (a.thenMap f.send) (a.thenMap (fixed _ (point p)))
  unfold a
  erw [fixed_post,Selection.on_point,k]
  rfl

theorem projections_dk (X : Model n) :
    (second (walking n) X).read.DK ∧ (first X (walking n)).read.DK := by
  constructor
  · apply (Globular.Arrow.criterion _).mp
    exact fun t => (pointlike n t).forget (visit (baseVertex n) t)
      (product_equiv (walking n) X t)
  apply (Globular.Arrow.criterion _).mp
  exact fun t => (pointlike n t).forget (visit (baseVertex n) t)
    (Pasting.Translation.flip (product_equiv X (walking n) t))

variable {O : Type} {H : O → O → Model n} (D : Operation H) {x : O}
    {p : Vertex (H x x)} {f : Arrow (walking n) (H x x)} (k : Hits f p)
    (y : O)

include k in
theorem left_span :
    Same ((bindLeft f (H x y)).seq (D.mul x x y)).send
      ((second (walking n) (H x y)).send.thenMap (Actions.precompose D p y)) := by
  rw [Globular.Arrow.compose]
  have a : Same ((bindLeft f (H x y)).send.thenMap (first (H x x) (H x y)).send)
      (fixed _ (point p)) := by
    rw [Selection.left_fixed]
    exact (constant_selector k).pre _
  have b : Same ((bindLeft f (H x y)).send.thenMap (second (H x x) (H x y)).send)
      (second (walking n) (H x y)).send := by rw [Selection.left_free]; rfl
  exact ((Actions.recovers D x x y).symm.pre (bindLeft f (H x y)).send).trans
    ((a.pair b).post (Actions.multiply D x x y))

include k in
theorem right_span :
    Same ((bindRight f (H y x)).seq (D.mul y x x)).send
      ((first (H y x) (walking n)).send.thenMap (Actions.postcompose D p y)) := by
  rw [Globular.Arrow.compose]
  have a : Same ((bindRight f (H y x)).send.thenMap (second (H y x) (H x x)).send)
      (fixed _ (point p)) := by
    rw [Selection.right_fixed]
    exact (constant_selector k).pre _
  have b : Same ((bindRight f (H y x)).send.thenMap (first (H y x) (H x x)).send)
      (first (H y x) (walking n)).send := by rw [Selection.right_free]; rfl
  exact ((Actions.recovers D y x x).symm.pre (bindRight f (H y x)).send).trans
    ((b.pair a).post (Actions.multiply D y x x))

variable {P : Chosen n} {M : Assigned P} (h : ByLabels M)

include h in
private theorem transfer {W : Model n} (a b : Arrow W X)
    (l : Transform (Actions.valueAt X) (Actions.valueAt X))
    (r : Transform (P X).obj (P X).obj)
    (v : Same a.send (b.send.thenMap l))
    (u : Same (l.thenMap (P X).compare) ((P X).compare.thenMap r)) :
    Interval (entry M a) ((entry M b).thenMap r) := by
  have t : InjectiveFibrant (P X).obj := (P X).complete.fibrant.injective
  apply Theta.Direct.Interval.of_related t
  apply (Entire.into_equiv (P W).weak t).one
  exact (square h a).symm.trans ((v.post (P X).compare).trans
    ((u.pre b.send).trans ((square h b).post r)))

include k

theorem left_action :
    Interval (entry M ((bindLeft f (H x y)).seq (D.mul x x y)))
      ((entry M (second (walking n) (H x y))).thenMap (precompose h D p y)) :=
  transfer h _ _ _ _ (left_span D k y) (left_square h D p y)

theorem right_action :
    Interval (entry M ((bindRight f (H y x)).seq (D.mul y x x)))
      ((entry M (first (H y x) (walking n))).thenMap (postcompose h D p y)) :=
  transfer h _ _ _ _ (right_span D k y) (right_square h D p y)

omit k in
private theorem cancel_projection {C : Theta.Cat} {A B : Pre C}
    {a b : Transform A B} {u : Transform B B} (c : InjectiveFibrant B)
    (w : ∀ i, Pasting.HEquiv (b.val i)) (e : Interval a (b.thenMap u)) :
    Interval u (Transform.id _) ↔ Interval a b := by
  rw [Theta.Direct.Interval.iff_related c,Theta.Direct.Interval.iff_related c]
  have v := Theta.Direct.Interval.related e
  exact ⟨fun r => v.trans (r.pre b),
    fun r => (Entire.into_equiv (f := b) w c).one (v.symm.trans r)⟩

include h in
/-- Once a selector is given, both projections are DK and the strict
actions are homotopic to them exactly for the weak units. -/
theorem unit_spans :
    Weak D p ↔
      (∀ y, Interval (entry M ((bindLeft f (H x y)).seq (D.mul x x y)))
        (entry M (second (walking n) (H x y)))) ∧
      (∀ y, Interval (entry M ((bindRight f (H y x)).seq (D.mul y x x)))
        (entry M (first (H y x) (walking n)))) := by
  rw [← weak_iff h,quasi_unit]
  exact and_congr
    (forall_congr' fun y => cancel_projection (P (H x y)).complete.fibrant.injective
      ((h.detect M _).mpr (projections_dk (H x y)).1) (left_action D k y h))
    (forall_congr' fun y => cancel_projection (P (H y x)).complete.fibrant.injective
      ((h.detect M _).mpr (projections_dk (H y x)).2) (right_action D k y h))

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
