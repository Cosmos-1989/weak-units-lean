module
public import Geometry.NormalizedRowDiagram
public import Geometry.CylinderLabel
public import WeakUnits.BinaryPresentation

@[expose] public section

/-! # The labelled universal property for the actual coproduct and its cylinder comparison -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Family
variable (F : I → PositiveDiagram n)

abbrev copresheaf := ∐ completedAt F

def coproductLabel : Mor (union F).space (Positive.restrict (site n) (read (copresheaf F))) :=
  (sumMap fun i => Realization.insert (tags F i)).seq
    (Positive.arrow (site n) (readMap (sumIso F).hom))

theorem coproductLabel_presents : succeeds (union F).marking (coproductLabel F) := by
  have h : Realization.Pointwise (readMap (sumIso F).hom) := fun x => point_iso (sumIso F) x
  exact (Coproduct.universal (tags F)).post h.local

theorem coproductLabel_injection (i : I) :
    (Assembly.inj (fun i => (F i).space) i).seq (coproductLabel F) =
      (label (tags F i)).seq
        (Positive.arrow (site n) (readMap (Sigma.ι (completedAt F) i))) :=
  congrArg (fun p : Explicit.terms (original F) i ⟶ copresheaf F => (Realization.insert (tags F i)).seq
    (Positive.arrow (site n) (readMap p))) (sum_leg F i)

theorem coproductLabel_total :
    (coproductLabel F).seq (Positive.arrow (site n) (readMap (fromSum F))) =
      label (union F).marking := by
  have c : (sumIso F).hom ≫ fromSum F =
      transform (Coproduct.compare (tags F)) ≫ (iso (union F).marking).inv := by
    erw [Iso.eq_comp_inv, Category.assoc]
    exact sum_square F
  exact (congrArg (fun p : Explicit.tagged (original F) ⟶ completed (union F).marking => (sumMap fun i => Realization.insert (tags F i)).seq
      (Positive.arrow (site n) (readMap p))) c).trans
    (congrArg (fun a => a.seq (Positive.arrow (site n) (readMap (iso (union F).marking).inv)))
      (Coproduct.on_labels (tags F)))

end Family

end
end WeakUnits.Geometry.Sites.MarkedCompletion
