module
public import Geometry.MarkedNaturalComparisons
public import Mathlib.CategoryTheory.Localization.Construction

@[expose] public section

/-! # Natural isomorphisms on marked mapping spaces after inverting weak equivalences -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
variable {D : Type*} [Category* D] {L : SSet.{0} ⥤ D} (w : Small.weak.IsInvertedBy L)

def invert {F G : Pairs n ⥤ SSet.{0}} (t : F ⟶ G) (e : ∀ i, Equivalent (t.app i))
    (w : Small.weak.IsInvertedBy L) : F ⋙ L ≅ G ⋙ L := by
  have h (i) : IsIso ((Functor.whiskerRight t L).app i) := w _ (e i).weak
  let _ : IsIso (Functor.whiskerRight t L) := NatIso.isIso_of_isIso_app _
  exact asIso (Functor.whiskerRight t L)

variable (n)

def strictIso (w : Small.weak.IsInvertedBy L) : mappings n ⋙ L ≅ labels n ⋙ L :=
  invert (projection n) (fun a => (comparisons a).project) w

def positiveIso (w : Small.weak.IsInvertedBy L) : mappings n ⋙ L ≅ positive n ⋙ L :=
  invert (toPositive n) (fun a => (comparisons a).positive) w

def pureIso (w : Small.weak.IsInvertedBy L) : positive n ⋙ L ≅ onPure n ⋙ L :=
  invert (toPure n) (fun a => (comparisons a).pureSite) w

def rowIso (w : Small.weak.IsInvertedBy L) : onPure n ⋙ L ≅ onRows n ⋙ L :=
  invert (toRectangles n) (fun a => (comparisons a).rectangle) w

def gridIso (w : Small.weak.IsInvertedBy L) : mappings n ⋙ L ≅ onRows n ⋙ L :=
  invert (projection n ≫ directly n) (fun a => (comparisons a).grid) w

theorem factorization :
    positiveIso n w ≪≫ pureIso n w ≪≫ rowIso n w = gridIso n w := by
  apply Iso.ext
  apply NatTrans.ext
  funext a
  change L.map ((toPositive n).app a) ≫ L.map ((toPure n).app a) ≫
    L.map ((toRectangles n).app a) = L.map ((projection n ≫ directly n).app a)
  rw [← L.map_comp,← L.map_comp,← commutes]
  rfl

theorem canonical :
    Nonempty (mappings n ⋙ Small.weak.Q ≅ onRows n ⋙ Small.weak.Q) :=
  ⟨gridIso n (Localization.inverts Small.weak.Q Small.weak)⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
