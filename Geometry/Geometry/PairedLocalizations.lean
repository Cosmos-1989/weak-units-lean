module
public import Geometry.LocalizerComparison
public import WeakUnits.LocalizedInverses

@[expose] public section

/-! # Specified two-sided comparison on arbitrary Mathlib localizations -/

namespace WeakUnits.Geometry.Categories
open CategoryTheory
noncomputable section
universe u v w z

variable {C : Ordinary.Relative.{u,v}} {D : Ordinary.Relative.{w,z}}
    {F : Ordinary.RelFun C D} {G : Ordinary.RelFun D C}
    {M N : Type*} [Category* M] [Category* N]
    (L : Base C ⥤ M) (R : Base D ⥤ N) [L.IsLocalization (weak C)] [R.IsLocalization (weak D)]

open CategoryTheory.Localization (uniq compUniqFunctor compUniqInverse)
open CategoryTheory.Functor (associator isoWhiskerLeft isoWhiskerRight)

/-- Change the localization model at both ends of a functor. -/
def compare (F : Ordinary.RelFun C D) :
    (localizer F).functor ⋙ R ≅ L ⋙ ((uniq L (includeWords C) (weak C)).functor ⋙
      functor F.induced ⋙ (uniq R (includeWords D) (weak D)).inverse) := by
  let A := (uniq L (includeWords C) (weak C)).functor
  let B := (uniq R (includeWords D) (weak D)).inverse
  let f := (localizer F).functor
  let g := functor F.induced
  exact calc
    f ⋙ R ≅ f ⋙ includeWords D ⋙ B :=
      isoWhiskerLeft f (compUniqInverse R (includeWords D) (weak D)).symm
    _ ≅ (f ⋙ includeWords D) ⋙ B := (associator _ _ _).symm
    _ ≅ (includeWords C ⋙ g) ⋙ B := isoWhiskerRight (eqToIso (square F)) B
    _ ≅ includeWords C ⋙ g ⋙ B := associator _ _ _
    _ ≅ (L ⋙ A) ⋙ g ⋙ B := isoWhiskerRight (compUniqFunctor L (includeWords C) (weak C)).symm _
    _ ≅ L ⋙ A ⋙ g ⋙ B := associator _ _ _

def transport (p : Ordinary.AdjointPair F.induced G.induced) : M ≌ N :=
  (uniq L (includeWords C) (weak C)).trans
    ((words p).trans (uniq R (includeWords D) (weak D)).symm)

theorem paired (p : Ordinary.AdjointPair F.induced G.induced) :
    ∃ e : M ≌ N, Nonempty ((localizer F).functor ⋙ R ≅ L ⋙ e.functor) ∧
      Nonempty ((localizer G).functor ⋙ L ≅ R ⋙ e.inverse) :=
  ⟨transport L R p,⟨compare L R F⟩,⟨compare R L G⟩⟩

/-- The specific forward and backward functors realize a single equivalence
on the localized categories of Mathlib. -/
structure Pair (F : Ordinary.RelFun C D) (G : Ordinary.RelFun D C) : Prop where
  forward : (localizer F).IsLocalizedEquivalence
  backward : (localizer G).IsLocalizedEquivalence
  together : ∃ e : (weak C).Localization ≌ (weak D).Localization,
    Nonempty ((localizer F).functor ⋙ (weak D).Q ≅ (weak C).Q ⋙ e.functor) ∧
    Nonempty ((localizer G).functor ⋙ (weak C).Q ≅ (weak D).Q ⋙ e.inverse)

theorem pair (p : Ordinary.AdjointPair F.induced G.induced) : Pair F G :=
  ⟨localized F p.equivalence,localized G p.swap.equivalence,paired _ _ p⟩

theorem from_localized {A B : Ordinary.Relative.{1,0}} {U : Ordinary.RelFun A B}
    {V : Ordinary.RelFun B A} (h : Ordinary.LocalizedInverses U V) :
    Pair U V := by
  obtain ⟨p⟩ := h.adjunction
  exact pair p

end
end WeakUnits.Geometry.Categories
