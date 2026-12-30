module
public import Geometry.MarkedTestSources

@[expose] public section

/-! # Descent to the product of the two ordinary localizations with a specified comparison -/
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

abbrev localized (n : ℕ) := V.Q.op.prod (targetWeak n).Q

theorem localizes (n : ℕ) : (localized V n).IsLocalization (joint V n) := by
  unfold localized joint
  infer_instance

def comparisonIso (E : J ⥤ PositiveDiagram n) (p : F ⟶ G) (h : ∀ a, Equivalent (p.app a)) :
    derivedOn E F ≅ derivedOn E G :=
  Functor.isoWhiskerLeft (arguments E) (invert p h
    (CategoryTheory.Localization.inverts Small.weak.Q Small.weak))

namespace ExactSource
variable {E V} (u : ExactSource E V)

abbrev descended (u : ExactSource E V) (s : Test F) :=
  CategoryTheory.Localization.lift (derivedOn E F) (u.inverts s) (localized V n)

def recovers (u : ExactSource E V) (s : Test F) :
    localized V n ⋙ u.descended s ≅ derivedOn E F :=
  CategoryTheory.Localization.fac _ (u.inverts s) _

def transport (u : ExactSource E V) (s : Test F) (t : Test G)
    (p : F ⟶ G) (h : ∀ a, Equivalent (p.app a)) :
    u.descended s ≅ u.descended t :=
  liftNatIso (localized V n) (joint V n) (derivedOn E F) (derivedOn E G)
    (u.descended s) (u.descended t) (comparisonIso E p h)

theorem at_pair (s : Test F) (t : Test G) (p : F ⟶ G) (h : ∀ a, Equivalent (p.app a))
    (x : Jᵒᵖ × Targets n) :
    (u.transport s t p h).hom.app ((localized V n).obj x) =
      (u.recovers s).hom.app x ≫ Small.weak.Q.map (p.app ((arguments E).obj x)) ≫
        (u.recovers t).inv.app x :=
  liftNatTrans_app (localized V n) (joint V n) (derivedOn E F) (derivedOn E G)
    (u.descended s) (u.descended t) (comparisonIso E p h).hom x

end ExactSource

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
