module
public import Geometry.ArbitraryProductLocalization
public import Geometry.NerveTransformation

@[expose] public section

/-! # The ordinary nerve carries marked categorical products to marked simplicial products -/
namespace WeakUnits.Geometry.Joyal.Nerves
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
open Joyal.Marked
open SimplicialHo (Related diagrams)
noncomputable section
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    {W : MorphismProperty C} {V : MorphismProperty D} {U : MorphismProperty E}
    {A B T : SSet.{1}} {i : nerve C ⟶ A} {j : nerve D ⟶ B}
def mark (W : MorphismProperty C) (e : (nerve C) _⦋1⦌) :=
  W (e.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

theorem reflexive (W : MorphismProperty C) [W.ContainsIdentities] :
    Joyal.Marked.Reflexive (mark W) := by
  intro x
  change W (x.map (𝟙 (0 : Fin 1)))
  rw [x.map_id]
  exact W.id_mem _

def pair (C D : Type 1) [Category.{0} C] [Category.{0} D] :
    nerve C ⊗ nerve D ≅ nerve (C × D) where
  hom := { app := fun _ => ↾fun e => e.1.prod' e.2
           naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => ↾fun e => (e ⋙ CategoryTheory.Prod.fst C D,
                                      e ⋙ CategoryTheory.Prod.snd C D)
           naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem product_marks (e : (nerve C ⊗ nerve D) _⦋1⦌) :
    mark (W.prod V) ((pair C D).hom.app _ e) ↔ boxes (mark W) (mark V) e := Iff.rfl

def evaluate (F : C × D ⥤ E) : nerve C ⊗ nerve D ⟶ nerve E :=
  (pair C D).hom ≫ nerveMap F

theorem evaluate_marked {F : C × D ⥤ E} (k : ∀ ⦃x y : C × D⦄ (p : x ⟶ y),
    W.prod V p → U (F.map p)) {l : nerve E ⟶ T} (h : Inverts (mark U) l) :
    Inverts (boxes (mark W) (mark V)) (evaluate F ≫ l) := by
  intro e a
  exact h _ (k _ ((product_marks e).mpr a))

end
end WeakUnits.Geometry.Joyal.Nerves
