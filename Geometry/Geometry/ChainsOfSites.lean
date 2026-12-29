module
public import Geometry.QuillenAtSites

@[expose] public section

/-! # Composing comparison adjunctions and changing presentations of the same local objects -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
variable {C D : Theta.Cat} {V : Wide D} {W : Wide C}
  (I : Index V W) {X Y : Full C} {U Z : Full D}

open Mixed (join keep)

theorem AtSites.comp {E : Theta.Cat} {P : Presented C} {Q : Presented D} {T : Presented E}
    {F : Theta.Fun D C} {G : Theta.Fun E D} (h : AtSites P Q F) (k : AtSites Q T G) :
    AtSites P T (join G F) := by
  let := Recognition.model P
  let := Recognition.model Q
  let := Recognition.model T
  intro _ a
  exact (h.standard.comp k.standard).change a

theorem same_test {P Q : Presented C} (e : ∀ X, P.condition X ↔ Q.condition X)
    (f : X ⟶ Y) : P.tested f ↔ Q.tested f := by
  rw [P.read_test,Q.read_test]
  exact ⟨fun h T k => h T ((e T).mpr k),fun h T k => h T ((e T).mp k)⟩

theorem identity {P Q : Presented C} (e : ∀ X, P.condition X ↔ Q.condition X) :
    AtSites P Q (keep C) := by
  let p := Recognition.model P
  let q := Recognition.model Q
  intro R a
  have t : @QuillenEquivalence _ _ _ _ p q (𝟭 (Full C)) (𝟭 (Full C)) (Adjunction.id) := by
    refine @of_left _ _ _ _ p q (𝟭 (Full C)) (𝟭 (Full C)) Adjunction.id ?_ ?_ ?_
    · exact fun i h => (Recognition.left Q _).mpr ((Recognition.left P i).mp h)
    · exact fun i => (Recognition.equivalences P i).trans
        ((same_test e i).trans (Recognition.equivalences Q i).symm)
    intro X Y k f
    have w := (Recognition.equivalences P f).trans
        ((same_test e f).trans (Recognition.equivalences Q f).symm)
    exact w.symm
  exact @QuillenEquivalence.change _ _ _ _ p q (𝟭 (Full C)) (𝟭 (Full C)) R Adjunction.id t a

theorem change {P P' : Presented C} {Q Q' : Presented D} {F : Theta.Fun D C}
    (u : ∀ X, P.condition X ↔ P'.condition X)
    (v : ∀ Y, Q.condition Y ↔ Q'.condition Y) (h : AtSites P Q F) : AtSites P' Q' F :=
  AtSites.comp (AtSites.comp (identity (P := P') (Q := P) fun X => (u X).symm) h)
    (identity (P := Q) (Q := Q') v)

end
end WeakUnits.Geometry.Sites.Rectangular
