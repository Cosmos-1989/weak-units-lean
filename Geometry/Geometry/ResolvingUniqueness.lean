module
public import Geometry.ResolvingFactor

@[expose] public section

/-! # Descent and uniqueness detected on resolutions -/
namespace WeakUnits.Geometry.KanDerivation
open CategoryTheory
noncomputable section
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {S : C ⥤ C} (η : 𝟭 C ⟶ S)
    {F A B : C ⥤ E}
variable {α : F ⟶ A} (k : ∀ X, IsIso (α.app (S.obj X)))
    (l : ∀ X, IsIso (B.map (η.app X)))

include k l in
theorem detect {p q : A ⟶ B} (h : α ≫ p = α ≫ q) : p = q := by
  apply NatTrans.ext
  funext X
  have := l X
  have := k X
  have e : p.app (S.obj X) = q.app (S.obj X) :=
    (cancel_epi (α.app (S.obj X))).mp (NatTrans.congr_app h _)
  apply (cancel_mono (B.map (η.app X))).mp
  rw [← p.naturality,← q.naturality,e]

variable (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W] (G H : D ⥤ E)

theorem maps (w : ∀ X, W (η.app X)) (X) : IsIso ((L ⋙ H).map (η.app X)) := by
  have : IsIso (L.map (η.app X)) := Localization.inverts L W _ (w X)
  exact H.map_isIso _

def descend (p : L ⋙ G ⟶ L ⋙ H) : G ⟶ H :=
  (Localization.fullyFaithfulWhiskeringLeft L W E).preimage p

theorem descend_fac (p : L ⋙ G ⟶ L ⋙ H) : Functor.whiskerLeft L (descend W L G H p) = p :=
  (Localization.fullyFaithfulWhiskeringLeft L W E).map_preimage p

include W in
theorem descend_unique (p q : G ⟶ H) (e : Functor.whiskerLeft L p = Functor.whiskerLeft L q) :
    p = q :=
  Localization.natTrans_ext L W fun X => NatTrans.congr_app e X

end
end WeakUnits.Geometry.KanDerivation
