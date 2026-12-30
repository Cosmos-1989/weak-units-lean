module
public import Geometry.ArbitraryProductLocalization
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

@[expose] public section

/-! # The inner horn criterion is preserved by the simplicial opposite -/
namespace WeakUnits.Geometry.Joyal.Reversal
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related atBit interval)
variable {X Y Z T : SSet.{u}} {n : ℕ}
def turn (f : X.op ⟶ Y) : X ⟶ Y.op :=
  opFunctorCompOpFunctorIso.inv.app X ≫ opFunctor.map f

def back (f : X ⟶ Y.op) : X.op ⟶ Y :=
  opFunctor.map f ≫ opFunctorCompOpFunctorIso.hom.app Y

theorem turn_back (f : X ⟶ Y.op) : turn (back f) = f := rfl
theorem back_turn (f : X.op ⟶ Y) : back (turn f) = f := rfl

theorem turn_comp (f : X ⟶ Y) (g : Y.op ⟶ Z) :
    turn (opFunctor.map f ≫ g) = f ≫ turn g := rfl

theorem back_comp (f : X ⟶ Y) (g : Y ⟶ Z.op) :
    back (f ≫ g) = opFunctor.map f ≫ back g := rfl

theorem transfer (A : X.Subcomplex) (B : Y.Subcomplex) (e : X ≅ Y)
    (h : A.preimage e.inv = B) (t : (A : SSet) ⟶ Z)
    (k : ∀ f : (B : SSet) ⟶ Z, ∃ g : Y ⟶ Z, f = B.ι ≫ g) :
    ∃ g : X ⟶ Z, t = A.ι ≫ g := by
  have b : Subcomplex.range (B.ι ≫ e.inv) ≤ A := by
    rw [← Subcomplex.preimage_eq_top_iff,Subcomplex.preimage_comp,h,Subcomplex.preimage_ι]
  have a : Subcomplex.range (A.ι ≫ e.hom) ≤ B := by
    rw [← Subcomplex.preimage_eq_top_iff,Subcomplex.preimage_comp,← h,
      ← Subcomplex.preimage_comp A e.hom e.inv,e.hom_inv_id,Subcomplex.preimage_id,Subcomplex.preimage_ι]
  let r := Subcomplex.lift _ b
  let s := Subcomplex.lift _ a
  have m : s ≫ r = 𝟙 _ := by
    apply (cancel_mono A.ι).mp
    rw [Category.assoc,show r ≫ A.ι = B.ι ≫ e.inv from rfl,← Category.assoc,
      show s ≫ B.ι = A.ι ≫ e.hom from rfl,Category.assoc,e.hom_inv_id,
      Category.comp_id,Category.id_comp]
  obtain ⟨g,d⟩ := k (r ≫ t)
  refine ⟨e.hom ≫ g,?_⟩
  have w := congrArg (fun f => s ≫ f) d
  rwa [← Category.assoc,m,Category.id_comp,← Category.assoc,
    show s ≫ B.ι = A.ι ≫ e.hom from rfl,Category.assoc] at w

theorem opposite_quasi (X : SSet.{u}) [X.Quasicategory] : X.op.Quasicategory where
  hornFilling' m i t hi hj := by
    have p : 0 < i.rev := by grind
    have q : i.rev < Fin.last (m+2) := by grind
    obtain ⟨g,k⟩ := transfer Λ[m+2,i].op Λ[m+2,i.rev] (stdSimplex.opIso ⦋m+2⦌)
      (op_horn i) (back t) (Quasicategory.hornFilling p q)
    refine ⟨turn g,?_⟩
    rw [← turn_comp,← turn_back t]
    exact congrArg turn k

end
end WeakUnits.Geometry.Joyal.Reversal
