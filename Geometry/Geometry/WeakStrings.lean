module
public import Geometry.OrdinaryCategories
public import WeakUnits.Rezk
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section

/-! # Strings with objectwise weak natural transformations -/

namespace WeakUnits.Geometry.Strings
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
universe u v
variable {C D : Ordinary.Relative.{u,v}} {m n k l : ℕ}

theorem multiplicative (l : Rezk.WeakLaws C) (h : ∀ x, C.weak (C.one x)) :
    (weak C).IsMultiplicative where
  id_mem _ := h _
  comp_mem _ _ a b := l.compose a b

variable [hC : (weak C).IsMultiplicative] [hD : (weak D).IsMultiplicative]

instance weakStrings (C : Ordinary.Relative.{u,v}) [(weak C).IsMultiplicative] (k : ℕ) :
    ((weak C).functorCategory (Fin (k+1))).IsMultiplicative where
  id_mem X i := (weak C).id_mem (X.obj i)
  comp_mem f g a b i := (weak C).comp_mem (f.app i) (g.app i) (a i) (b i)

/-- The wide subcategory of strings whose arrows are weak at every index. -/
abbrev Diagrams (C : Ordinary.Relative.{u,v}) [(weak C).IsMultiplicative] (k : ℕ) :=
  WideSubcategory ((weak C).functorCategory (Fin (k+1)))

def includeAll (C : Ordinary.Relative.{u,v}) [(weak C).IsMultiplicative] (k : ℕ) :
    Diagrams C k ⥤ ComposableArrows (Base C) k :=
  wideSubcategoryInclusion _

def send (F : Ordinary.RelFun C D) (k : ℕ) : Diagrams C k ⥤ Diagrams D k where
  obj x := ⟨x.obj ⋙ (localizer F).functor⟩
  map f := ⟨Functor.whiskerRight f.hom (localizer F).functor,fun i => F.weak _ (f.property i)⟩
  map_id _ := WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ => F.one _))
  map_comp _ _ := WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ => F.mul _ _))

def restrict (C : Ordinary.Relative.{u,v}) [(weak C).IsMultiplicative]
    (d : ⦋k⦌ ⟶ ⦋l⦌) : Diagrams C l ⥤ Diagrams C k where
  obj x := ⟨(SimplexCategory.toCat.map d).toFunctor ⋙ x.obj⟩
  map f := ⟨Functor.whiskerLeft (SimplexCategory.toCat.map d).toFunctor f.hom,
    fun i => f.property (d.toOrderHom i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem send_restrict (F : Ordinary.RelFun C D) (d : ⦋k⦌ ⟶ ⦋l⦌) :
    send F l ⋙ restrict D d = restrict C d ⋙ send F k :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

end
end WeakUnits.Geometry.Strings
