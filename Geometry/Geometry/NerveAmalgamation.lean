module
public import Geometry.StrictNervePasting

@[expose] public section

/-! # The comparison with the nerve of the free skeleton from the displayed pushout -/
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

abbrev source (m : I → (rim S ⟶ X)) :=
  pushout (images (P := P) m) (edges h S B I)

variable (k : ∀ i, inc h S B ≫ t i = m i ≫ l)

def comparison : source h S B m ⟶ (nerve P).obj Y :=
  pushout.desc ((nerve P).map l) (images (P := P) t) (square_commutes h S B k)

theorem old_part : pushout.inl _ _ ≫ comparison h S B k = (nerve P).map l :=
  pushout.inl_desc _ _ _

theorem new_part : pushout.inr _ _ ≫ comparison h S B k = images (P := P) t :=
  pushout.inr_desc _ _ _

theorem on_cell (x : I) :
    (Sigma.ι (summands I (P.nerve (P.shape w))) x ≫ pushout.inr _ _) ≫ comparison h S B k =
      (nerve P).map (t x) := by
  rw [Category.assoc,new_part]
  exact summand_images t x

structure Result (m : I → (rim S ⟶ X)) (l : X ⟶ Y) (t : I → (globe P w ⟶ Y))
    (k : ∀ i, inc h S B ≫ t i = m i ≫ l) : Prop where
  strict : Nonempty (IsColimit (join h S B k))
  inclusion : Mono (edges h S B I)
  pushout_square : Sites.Shapes (images (P := P) m) (edges h S B I)
    (pushout.inl (images (P := P) m) (edges h S B I))
    (pushout.inr (images (P := P) m) (edges h S B I))
  monic : Mono (comparison h S B k)
  segal : SegalSpace.equivalences (Support.thetaSystem n) (comparison h S B k)
  tests : PastingStep.Tested (comparison h S B k)
  models : PastingStep.LocalCofibration (comparison h S B k)
  any : ∀ {T : Sites.Full (theta n)} {i : (nerve P).obj X ⟶ T}
    {j : Repeated.sum I (P.nerve (P.shape w)) ⟶ T},
    IsPushout (images (P := P) m) (edges h S B I) i j →
      ∀ f : T ⟶ (nerve P).obj Y, i ≫ f = (nerve P).map l → j ≫ f = images (P := P) t →
        PastingStep.Tested f ∧ PastingStep.LocalCofibration f

theorem result (c : Nonempty (IsColimit (join h S B k)))
    (p : Conclusion (family S m) (P.map l) (z := w) (B := P.nerve Y.val) t) :
    Result h S B m l t k := by
  have r := arbitrary h S B (IsPushout.of_hasPushout (images (P := P) m) (edges h S B I)) p _
    (old_part h S B k) (new_part h S B k)
  exact ⟨c,mono h S B I,Sites.shapes (IsPushout.of_hasPushout _ _),
    r.1.mono,r.1.segalTest,r.1,r.2,fun q f e b => arbitrary h S B q p f e b⟩

end
end WeakUnits.Geometry.Unital.Boundaries
