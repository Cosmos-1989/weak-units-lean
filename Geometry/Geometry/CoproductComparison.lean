module
public import Geometry.PresheafCopies

@[expose] public section

/-! # Changing both copies in an attaching span to Mathlib coproducts -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.NerveStep
namespace Repeated
variable {C : Theta.Cat} {I : Type} {F : Full C} {P Q : SetPre C}

abbrev sum (I : Type) (P : SetPre C) := ∐ summands I P

def desc (a : obj I P ⟶ F) : sum I P ⟶ F :=
  Sigma.desc (f := summands I P) (fun i => injection i P ≫ a)

theorem descent (a : obj I P ⟶ F) : (iso I P).hom ≫ desc a = a := by
  apply Repeated.ext
  intro i
  rw [← Category.assoc,leg]
  exact Sigma.ι_comp_desc _ _

def map (I : Type) (f : NatMap P Q) : sum I P ⟶ sum I Q :=
  Limits.Sigma.map (g := summands I P) (f := summands I Q) (fun _ => transform f.const)

def onCopies (I : Type) (f : NatMap P Q) : NatMap (copies I P) (copies I Q) :=
  combine (fun i => f.seq (summand i Q))

theorem change (I : Type) (f : NatMap P Q) :
    (iso I P).hom ≫ map I f = transform (onCopies I f).const ≫ (iso I Q).hom := by
  apply Repeated.ext
  intro i
  rw [← Category.assoc,leg]
  unfold map
  rw [Sigma.ι_map,← leg,← Category.assoc,← Category.assoc]
  rfl

variable {G : Full C} {f : NatMap P Q} {a : obj I P ⟶ F} {c : sum I Q ⟶ G} {d : F ⟶ G}

theorem restrict (w : IsPushout (map I f) (desc a) c d) :
    IsPushout (transform (onCopies I f).const) a ((iso I Q).hom ≫ c) d := by
  refine w.of_iso' (iso I P) (iso I Q) (Iso.refl _) (Iso.refl _) (change I f) ?_ ?_ ?_
  · rw [descent,Iso.refl_hom,Category.comp_id]
  · rw [Iso.refl_hom,Category.comp_id]
  rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]

theorem compatible {b : obj I Q ⟶ G}
    (k : transform (onCopies I f).const ≫ b = a ≫ d) :
    map I f ≫ desc b = desc a ≫ d := by
  rw [← cancel_epi (iso I P).hom,← Category.assoc,change,Category.assoc,descent,
    ← Category.assoc,descent,k]

end Repeated
end
end WeakUnits.Geometry.Sites
