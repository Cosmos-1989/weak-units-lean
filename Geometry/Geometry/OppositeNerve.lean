module
public import Geometry.OppositeLocalization
public import Geometry.MarkedCategoryProduct

@[expose] public section

/-! # Naturality of the reversed string isomorphism of nerves -/
namespace WeakUnits.Geometry.Joyal.Reversal
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related atBit interval)
variable {X Y Z T : SSet.{u}} {n : ℕ}
open CategoryTheory (ComposableArrows)
variable {C : Type 1} [Category.{0} C]
def flip (n : ℕ) : Fin (n+1) ⥤ (Fin (n+1))ᵒᵖ where
  obj i := op i.rev
  map f := (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))).op

theorem flip_twice (n : ℕ) : flip n ⋙ (flip n).leftOp = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => Fin.rev_rev x) ?_
  intros
  apply Subsingleton.elim

theorem flip_natural {a b : SimplexCategory} (f : a ⟶ b) :
    flip a.len ⋙ (SimplexCategory.toCat.map f).toFunctor.op =
      (SimplexCategory.toCat.map (SimplexCategory.rev.map f)).toFunctor ⋙ flip b.len := by
  refine CategoryTheory.Functor.ext (fun x => ?_) ?_
  · change op (f.toOrderHom x.rev) = op (f.toOrderHom x.rev).rev.rev
    rw [Fin.rev_rev]
  intros
  have thin {x y : (Fin (b.len+1))ᵒᵖ} (g h : x ⟶ y) : g = h :=
    congrArg Quiver.Hom.op (Subsingleton.elim g.unop h.unop)
  apply thin

def reverseStrings (C : Type 1) [Category.{0} C] (n : ℕ) :
    ComposableArrows Cᵒᵖ n ≃ ComposableArrows C n where
  toFun s := flip n ⋙ s.leftOp
  invFun s := flip n ⋙ s.op
  left_inv s := by
    change (flip n ⋙ (flip n).leftOp) ⋙ s = s
    rw [flip_twice]
    rfl
  right_inv s := by
    change (flip n ⋙ (flip n).leftOp) ⋙ s = s
    rw [flip_twice]
    rfl

def nerveIso (C : Type 1) [Category.{0} C] : nerve Cᵒᵖ ≅ (nerve C).op :=
  NatIso.ofComponents (fun d => Equiv.toIso (reverseStrings C d.unop.len)) (by
    intro a b f
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun t => t ⋙ x.leftOp) (flip_natural f.unop))

theorem marked (W : MorphismProperty C) (e : (nerve Cᵒᵖ) _⦋1⦌) :
    marks (Nerves.mark W) ((nerveIso C).hom.app _ e) ↔ Nerves.mark W.op e := Iff.rfl

end
end WeakUnits.Geometry.Joyal.Reversal
