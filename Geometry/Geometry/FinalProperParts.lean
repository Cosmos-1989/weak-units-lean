module
public import Geometry.ExactProperParts
public import Mathlib.CategoryTheory.Limits.Final

@[expose] public section

/-! # Computing ordinary colimits on a final family with proper cuts -/
namespace WeakUnits.Geometry.Sites.PresentationColimits
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment
open CollapseQuotient (Presheaves data)
open FullComparison (asFunctor)
variable {C : Theta.Cat} {P Q : SetPre C} {B D : Part P}
namespace FinalParts
variable {I : Type} [SmallCategory I] (F : I ⥤ Index B) (S : Support C)
    (h : ∀ i, cut B (F.obj i).val.label = S.proper (F.obj i).val.src)

def component (i : I) :
    (F ⋙ parts B B).obj i ≅ (ProperFaces.J S (F.obj i).val.src).toFunctor :=
  eqToIso (congrArg (fun X => (ProperFaces.domain X).toFunctor) (h i))

def diagram : I ⥤ Presheaves C :=
  (F ⋙ parts B B).copyObj _ (component F S h)

def identified : diagram F S h ≅ F ⋙ parts B B :=
  ((F ⋙ parts B B).isoCopyObj _ (component F S h)).symm

def toShapes : diagram F S h ⟶ F ⋙ shapes B :=
  (identified F S h).hom ≫ Functor.whiskerLeft F (inclusions B B)

private theorem sub_leg {z : C.Obj} {X Y : Part (yo (C := C) z)} (e : X = Y) :
    (eqToIso (congrArg (fun U => (ProperFaces.domain U).toFunctor) e)).inv ≫
      (ProperFaces.domain X).ι = (ProperFaces.domain Y).ι := by
  cases e
  exact Category.id_comp _

theorem leg (i : I) :
    (toShapes F S h).app i = (ProperFaces.J S (F.obj i).val.src).ι :=
  sub_leg (h i)

def cocone : Cocone (diagram F S h) :=
  (Cocone.precompose (identified F S h).hom).obj ((partialCocone B B).whisker F)

def colimit [F.Final] : IsColimit (cocone F S h) :=
  (IsColimit.precomposeHomEquiv (identified F S h) _).symm
    ((Functor.Final.isColimitWhiskerEquiv F _).symm (partColimit B B))

def total [F.Final] : IsColimit ((collected B).whisker F) :=
  (Functor.Final.isColimitWhiskerEquiv F _).symm (totalColimit B)

theorem induced [F.Final] :
    (colimit F S h).desc ((Cocone.precompose (toShapes F S h)).obj ((collected B).whisker F)) =
      write (LocalPair.rim B).embed := by
  symm
  exact (colimit F S h).uniq
    ((Cocone.precompose (toShapes F S h)).obj ((collected B).whisker F))
    (write (LocalPair.rim B).embed) (fun _ => rfl)

end FinalParts
end
end WeakUnits.Geometry.Sites.PresentationColimits
