module
public import Geometry.KanQuillenProduct

@[expose] public section

/-! # Simplicial lifting for the horn and boundary structure on spaces -/
namespace WeakUnits.Geometry.Sites.PushoutProduct
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I} {K L : SSet.{0}}
  (u : A ⟶ B) (i : K ⟶ L) (p : X ⟶ Y)
  (P : Presented I)
local instance : ModelCategory SSet.{0} := KanQuillen.model

theorem kan_lifts : letI := Recognition.model P
    Cofibration u → Fibration p →
    Fibration (restriction u p) ∧
      ((WeakEquivalence u ∨ WeakEquivalence p) → WeakEquivalence (restriction u p)) := by
  let := Recognition.model P
  intro a b
  have r := sm7 u p P a b
  exact ⟨r.1,fun e => (KanQuillen.weak _).mpr (r.2 e).2⟩

variable {Z : Full I} {a : tensor B K ⟶ Z} {b : tensor A L ⟶ Z}
  (w : IsPushout (tensorMap u (𝟙 K)) (tensorMap (𝟙 A) i) a b)

include w in
theorem kan_product : letI := Recognition.model P
    Cofibration u → Cofibration i → Cofibration (w.desc _ _ (commutes u i)) ∧
      ((WeakEquivalence u ∨ WeakEquivalence i) → WeakEquivalence (w.desc _ _ (commutes u i))) := by
  let := Recognition.model P
  intro h k
  have d := product u i P w h ((KanQuillen.cofibration i).mp k)
  exact ⟨d.1,fun e => d.2 (e.imp_right (KanQuillen.weak i).mp)⟩

end
end WeakUnits.Geometry.Sites.PushoutProduct
