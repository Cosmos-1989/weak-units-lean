module
public import Geometry.DiagramsOfModels
public import WeakUnits.GlobularInverses
public import WeakUnits.GlobularRepresentation

@[expose] public section

/-! # Representability in the Mathlib category of Θ₄ diagrams -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

open Ordinary (Relative RelFun DiagramInverses)
open Theta.Positive.Rect.Multi (diagrams)
open Rezk.Kan (RelativeIso)
open ObjectProperty (homMk)
variable {P : ObjectProperty (Full C)} {p : Pre C → Prop}

open Positive.Rect (product)
open Positive.Rect.Multi (truncated)
open SSet
variable {n : ℕ}

open Cells Cells.Native
open Tamsamani (DetectsWeak)

/-- Realization on the original recursive source, with all the simplicial
presheaves regarded as Mathlib functors on the opposite of Θₙ. -/
def realize (n : ℕ) : RelFun (Globular.source n) (thetaModels n) :=
  (Globular.realization n).follow (theta_description n).write

def choose : RelFun (thetaModels 4) (Globular.source 4) :=
  (theta_description 4).parse.follow Globular.fromTheta

theorem detects_realize (n : ℕ) : DetectsWeak (realize n) :=
  fun f => ⟨fun h => (Globular.reflects f).mp ((theta_description n).relative_iso.reflects _ h),
    (realize n).weak f⟩

theorem detects_choose : DetectsWeak choose := by
  intro A B f
  refine ⟨fun h => ?_,choose.weak f⟩
  exact (pointwise_fibrant f.hom A.property.1.1 B.property.1.1).mpr
    ((Globular.reflects_theta (X := (theta_description 4).parse.obj A)
      (Y := (theta_description 4).parse.obj B) ((theta_description 4).parse.map f)).mp h)

theorem diagram_inverses : DiagramInverses (realize 4) choose :=
  Globular.theta_diagrams.comp (theta_description 4).diagrams_inverse

/-- Theorem 1.1 with both directions given by natural transformations.
The two inverse identities are in π₀ of the simplicial mapping spaces. -/
theorem theorem_1_1 (A : Full (theta 4)) (c : Complete A) (t : Truncated A) :
    ∃ X : Globular.Model 4, ∃ f : ((realize 4).obj X).obj ⟶ A,
      pointwise _ f ∧ ∃ g : A ⟶ ((realize 4).obj X).obj, pointwise _ g ∧ Inverse f g := by
  obtain ⟨X,j,w,_⟩ := Globular.theorem_1_1 ((complete_iff _).mp c) ((truncated_iff _).mp t)
  let Y := (realize 4).obj X
  let f : Y.obj ⟶ A := target _ A j
  have k : Fibrant Y.obj := Y.property.1.1
  have h := (pointwise_fibrant f k c.1).mpr w
  exact ⟨X,f,h,inverse k c.1 f h⟩

theorem realization_criterion {X Y : (Globular.source n).Obj} (f : (Globular.source n).Hom X Y) :
    (Globular.source n).weak f ↔
      ∃ g, Inverse ((realize n).map f).hom g :=
  (detects_realize n f).symm.trans (pointwise_iff_inverse
    ((realize n).obj X).property.1.1 ((realize n).obj Y).property.1.1 _)

end Sites

end
end WeakUnits.Geometry
