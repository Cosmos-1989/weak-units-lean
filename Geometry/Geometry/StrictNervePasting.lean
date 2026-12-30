module
public import Geometry.BoundaryNerveSquare
public import Geometry.PastingModelCategory

@[expose] public section

/-! # Changing both legs of an arbitrary nerve pushout to strict coordinates -/
namespace WeakUnits.Geometry.Unital.Boundaries
open CategoryTheory Limits
open Theta Theta.Site StrictTower
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ} {P : Tests V n}
    {u v z w : (theta n).Obj}
    (h : P.ForFaces u v) (R : P.Shell z) (D : P.Ball z) (S : P.Shell w)
    (d : GlobeFaces (Support.thetaSystem n) z w)

open Rewriting.Computad Sites.FreeAttachment Theta.NerveStep
variable {I : Type} {X Y : Base V}
    (B : P.Ball w) (a : I → Bool → (globe P z ⟶ X))

open Sites Sites.Repeated

variable {m : I → (rim S ⟶ X)} {l : X ⟶ Y} {t : I → (globe P w ⟶ Y)}
    {T : Sites.Full (theta n)} {i : (nerve P).obj X ⟶ T}
    {j : Repeated.sum I (P.nerve (P.shape w)) ⟶ T}
    (W : IsPushout (images (P := P) m) (edges h S B I) i j)

include W in
theorem coordinates :
    IsPushout (boundaries (family S m)) (rimsMap I w) i ((copiesIso I B.iso).hom ≫ j) := by
  refine W.of_iso' (copiesIso I S.iso) (Iso.refl _) (copiesIso I B.iso) (Iso.refl _)
    ?_ (leg_square h S B I) ?_ ?_
  · erw [Iso.refl_hom,Category.comp_id]
    exact assign S m
  · exact (Category.id_comp i).trans (Category.comp_id i).symm
  erw [Iso.refl_hom,Category.comp_id]

include W in
theorem arbitrary
    (p : Conclusion (family S m) (P.map l) (z := w) (B := P.nerve Y.val) t)
    (f : T ⟶ (nerve P).obj Y)
    (e : i ≫ f = (nerve P).map l) (b : j ≫ f = images (P := P) t) :
    PastingStep.Tested f ∧ PastingStep.LocalCofibration f := by
  have k := p.arbitrary (coordinates h S B W) f e
    (by erw [Category.assoc,b]; exact cells B t)
  exact ⟨k,k.local_cofibration⟩

include W in
theorem homotopy (Z : Sites.Full (theta n)) (k : Fibrant Z) :
    FibrantSquare (pre j Z) (pre i Z) (pre (edges h S B I) Z)
      (pre (images (P := P) m) Z) :=
  fibrant_square W.flip (mono h S B I) k

end
end WeakUnits.Geometry.Unital.Boundaries
