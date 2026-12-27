module
public import Geometry.WordLocalization
public import WeakUnits.AdjointPair

@[expose] public section

/-! # Equivalences on arbitrary ordinary localizations, with specified inverse -/

namespace WeakUnits.Geometry.Categories
open CategoryTheory
noncomputable section
universe u v w z

section
variable {A : Ordinary.Category.{u,v}} {B : Ordinary.Category.{w,z}}
    {F : Ordinary.Fun A B} {G : Ordinary.Fun B A}

def unit (p : Ordinary.AdjointPair F G) : 𝟭 (Object A) ≅ functor F ⋙ functor G :=
  NatIso.ofComponents (fun x => iso (p.left x.val)) (fun _ => p.left_nat _)

def adjunction (p : Ordinary.AdjointPair F G) : Object A ≌ Object B where
  functor := functor F
  inverse := functor G
  unitIso := unit p
  counitIso := (unit p.swap).symm
  functor_unitIso_comp x := by
    change B.mul (F.map (p.left x.val).to) (p.right (F.obj x.val)).inv = _
    rw [p.first]
    exact (p.right _).unit
end

variable {C : Ordinary.Relative.{u,v}} {D : Ordinary.Relative.{w,z}}
    (F : Ordinary.RelFun C D)

theorem square :
    (localizer F).functor ⋙ includeWords D = includeWords C ⋙ functor F.induced :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

theorem localized (h : Ordinary.Equivalence F.induced) :
    (localizer F).IsLocalizedEquivalence := by
  let : (functor F.induced).IsEquivalence := equivalence h
  let : CatCommSq (localizer F).functor (includeWords C)
      (includeWords D) (functor F.induced) := ⟨eqToIso (square F)⟩
  exact LocalizerMorphism.IsLocalizedEquivalence.mk' _ (includeWords C) (includeWords D)
    (functor F.induced)

theorem any_localizations (h : Ordinary.Equivalence F.induced)
    {M N : Type*} [Category* M] [Category* N]
    (L : Base C ⥤ M) (R : Base D ⥤ N) [L.IsLocalization (weak C)] [R.IsLocalization (weak D)]
    (K : M ⥤ N) [CatCommSq (localizer F).functor L R K] :
    K.IsEquivalence := by
  let := localized F h
  exact (localizer F).isEquivalence L R K

variable {F} {G : Ordinary.RelFun D C}

/-- The word model uses the given forward and backward maps on the nose. -/
def words (p : Ordinary.AdjointPair F.induced G.induced) : Words C ≌ Words D :=
  adjunction p

theorem forward (p : Ordinary.AdjointPair F.induced G.induced) :
    (localizer F).functor ⋙ includeWords D = includeWords C ⋙ (words p).functor :=
  square F

theorem backward (p : Ordinary.AdjointPair F.induced G.induced) :
    (localizer G).functor ⋙ includeWords C = includeWords D ⋙ (words p).inverse :=
  square G

end
end WeakUnits.Geometry.Categories
