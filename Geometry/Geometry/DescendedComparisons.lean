module
public import Geometry.MappingOnLocalizations

@[expose] public section

/-! # The localized comparison keeps the restriction to each site and its composition -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
variable {J : Type 1} [Category.{0} J]
    (E : J ⥤ PositiveDiagram n) (V : MorphismProperty J)
    {F G H : Pairs n ⥤ SSet.{0}} (s : Test F) (t : Test G) (r : Test H)
open CategoryTheory.Localization (lift fac liftNatIso liftNatTrans liftNatTrans_app)
variable [V.ContainsIdentities]

def mappingTest (n : ℕ) : Test (mappings n) :=
  ⟨𝟙 _,fun _ => equivalent ⟨Pasting.identity _,.refl _,.refl _⟩⟩

theorem lift_chain {C D A : Type*} [Category* C] [Category* D] [Category* A]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    {F G H K : C ⥤ A} (F' G' H' K' : D ⥤ A)
    [CategoryTheory.Localization.Lifting L W F F'] [CategoryTheory.Localization.Lifting L W G G']
    [CategoryTheory.Localization.Lifting L W H H'] [CategoryTheory.Localization.Lifting L W K K']
    (a : F ≅ G) (b : G ≅ H) (c : H ≅ K) (d : F ≅ K)
    (e : a.hom ≫ b.hom ≫ c.hom = d.hom) :
    liftNatIso L W F G F' G' a ≪≫ liftNatIso L W G H G' H' b ≪≫
      liftNatIso L W H K H' K' c = liftNatIso L W F K F' K' d := by
  apply Iso.ext
  change liftNatTrans L W F G F' G' a.hom ≫ liftNatTrans L W G H G' H' b.hom ≫
    liftNatTrans L W H K H' K' c.hom = liftNatTrans L W F K F' K' d.hom
  rw [CategoryTheory.Localization.comp_liftNatTrans,
    CategoryTheory.Localization.comp_liftNatTrans,e]

namespace ExactSource
variable {E V} (u : ExactSource E V)

def positiveIso (u : ExactSource E V) :
    u.descended (mappingTest n) ≅ u.descended (positiveTest n) :=
  u.transport _ _ _ (positiveTest n).equiv

def pureIso (u : ExactSource E V) :
    u.descended (positiveTest n) ≅ u.descended (pureTest n) :=
  u.transport _ _ (toPure n) fun a => (comparisons a).pureSite

def rowIso (u : ExactSource E V) :
    u.descended (pureTest n) ≅ u.descended (gridTest n) :=
  u.transport _ _ (toRectangles n) fun a => (comparisons a).rectangle

def directIso (u : ExactSource E V) :
    u.descended (mappingTest n) ≅ u.descended (gridTest n) :=
  u.transport _ _ _ (gridTest n).equiv

theorem composite (u : ExactSource E V) :
    u.positiveIso ≪≫ u.pureIso ≪≫ u.rowIso = u.directIso := by
  refine lift_chain (localized V n) (joint V n)
    (u.descended (mappingTest n)) (u.descended (positiveTest n)) (u.descended (pureTest n))
    (u.descended (gridTest n)) (comparisonIso E _ (positiveTest n).equiv)
    (comparisonIso E (toPure n) (fun a => (comparisons a).pureSite))
    (comparisonIso E (toRectangles n) (fun a => (comparisons a).rectangle))
    (comparisonIso E _ (gridTest n).equiv) ?_
  have h := factorization n (L := Small.weak.Q)
    (CategoryTheory.Localization.inverts Small.weak.Q Small.weak)
  exact congrArg (fun z => (Functor.isoWhiskerLeft (arguments E) z).hom) h

end ExactSource

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
