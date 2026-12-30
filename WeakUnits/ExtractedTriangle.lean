module
public import WeakUnits.ExtractedEnrichment

@[expose] public section

/-! # Exact comparison of the product of extracted hom models with a triangle -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test test_iff)
open Labels.Arrays (table liftEntry)
open Shift (includeAt restrictAt view compare comparison)
open Shift.Homs (H multiply compose)
noncomputable section
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {V : Tower w A.next n} {h : d < w}
    (r : (Tower.step h A V).Recursive) (b : d+1+n ≤ w) {a : B} {x y z : A.X a}
    {t : (theta n).Obj}
variable (x y z : A.X a)
abbrev p₁ := first (H r b x y) (H r b y z)
abbrev p₂ := second (H r b x y) (H r b y z)

def triangle := diagonal (U := V) (i := x) (j := y) (k := z)
  (view (p₁ r b x y z)) (view (p₂ r b x y z))

theorem projection₁ : (triangle r b x y z).thenMap ((array r a).fst x y z) =
    (p₁ r b x y z).send.thenMap (compare b (bd x y) r.tail) :=
  (diag_fst (r.admits.closed a) (view (p₁ r b x y z)) (view (p₂ r b x y z))).trans
    (Shift.Homs.realized_view r b _)

theorem projection₂ : (triangle r b x y z).thenMap ((array r a).snd x y z) =
    (p₂ r b x y z).send.thenMap (compare b (bd y z) r.tail) :=
  (diag_snd (r.admits.closed a) (view (p₁ r b x y z)) (view (p₂ r b x y z))).trans
    (Shift.Homs.realized_view r b _)

theorem output : (triangle r b x y z).thenMap ((array r a).out x y z) =
    (multiply r b x y z).send.thenMap (compare b (bd x z) r.tail) := by
  let p := p₁ r b x y z
  let q := p₂ r b x y z
  refine (diag_out (r.admits.closed a) (view p) (view q)).trans ?_
  exact (congrArg send (Shift.Homs.as_marked r b p q (r.admits.closed a)).symm).trans
    (Shift.Homs.realized_view r b (compose r b p q))

theorem pointwise : Pointwise (triangle r b x y z) := by
  intro t
  apply HEquiv.cancel_right ((array r a).binary r.tail.products x y z t)
  have p := congrArg (fun v => Transform.val v t) (projection₁ r b x y z)
  have q := congrArg (fun v => Transform.val v t) (projection₂ r b x y z)
  exact (congrArg (fun v => HEquiv v) (congr (congrArg Pasting.Coordinates.joint p) q)).mpr
    (Shift.Homs.pair_comparison r b x y z t)

end
end WeakUnits.Cells.Native.Enrichment.Extraction
