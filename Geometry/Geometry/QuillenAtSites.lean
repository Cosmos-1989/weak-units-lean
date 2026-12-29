module
public import Geometry.ComposingQuillenComparisons

@[expose] public section

/-! # From the enriched mapping test to Quillen equivalences on all simplicial presheaves -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
variable {C D : Theta.Cat} {V : Wide D} {W : Wide C}
  (I : Index V W) {X Y : Full C} {U Z : Full D}

variable (P : Presented C) (Q : Presented D)

/-- A comparison using any right adjoint to the literal restriction. -/
def AtSites (F : Theta.Fun D C) : Prop :=
  letI := Recognition.model P
  letI := Recognition.model Q
  ∀ {R : Full D ⥤ Full C} (a : pull F ⊣ R), QuillenEquivalence a

theorem change_of_site (d : Mixed.Comparison I P.condition Q.condition) :
    AtSites P Q I.toFun := by
  let := Recognition.model P
  let := Recognition.model Q
  suffices t : QuillenEquivalence (adjunction I) from fun {_} a => t.change a
  apply of_left
  · intro X Y i h
    exact (Recognition.left Q _).mpr ((mono_iff _).mpr
      (fun t => (mono_iff _).mp ((Recognition.left P _).mp h) (I.obj t)))
  · intro X Y u
    exact ((Recognition.equivalences P _).trans (P.read_test u)).trans
      ((d.local_iff P.theory _).trans
        ((Recognition.equivalences Q _).trans (Q.read_test ((pull I.toFun).map u))).symm)
  intro X U k f
  rw [transpose I]
  have m := (Q.agrees.objects U).mp ((Recognition.fibrant Q U).mp k)
  have e := d.transpose P.theory Q.theory m
    (Index.fullLift (F := I) (X := read X) (readMap f))
  have b := Index.full_lift (F := I) (X := read X) (readMap f)
  exact ((Recognition.equivalences Q _).trans (Q.read_test f)).trans
    (((iff_of_eq (congrArg (Theory.Local Q.condition) b)).symm.trans e.symm).trans
    ((Recognition.equivalences P _).trans (P.read_test (lift I f))).symm)

abbrev mathlib (F : Theta.Fun D C) := (functor F).op.ranAdjunction SSet.{0}

theorem AtSites.standard {P : Presented C} {Q : Presented D} {F : Theta.Fun D C}
    (h : AtSites P Q F) :
    letI := Recognition.model P
    letI := Recognition.model Q
    QuillenEquivalence (mathlib F) := h _

end
end WeakUnits.Geometry.Sites.Rectangular
