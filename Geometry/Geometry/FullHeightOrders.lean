module
public import Geometry.MathlibSubdomains

@[expose] public section

/-! # Extending by the empty presheaf preserves the complete lattice of subobjects -/

namespace WeakUnits.Geometry
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
namespace FullComparison
open CategoryTheory Opposite Sites
variable {C D : Theta.Cat} {X : SetPre C} {Y : SetPre D} {V : Pre C} {R : Pre D}

variable {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    (R : Pre (siteCat 4))

def order₁ (E : (objects O).Ends → Type) :
    Subfunctor (asFunctor (nerve₁ (free₁ E))) ≃o Subfunctor (asFunctor (nerve₄ (free₁ E))) :=
  orderIso (height₁ R E) (on_one R E)

def order₂ (G : (PathCode.paths E).Ends → Type) :
    Subfunctor (asFunctor (nerve₂ (free₂ G))) ≃o Subfunctor (asFunctor (nerve₄ (free₂ G))) :=
  orderIso (height₂ R G) (on_two R G)

def order₃ (K : (free (PathCode.paths E).next G).Ends → Type) :
    Subfunctor (asFunctor (nerve₃ (free₃ K))) ≃o Subfunctor (asFunctor (nerve₄ (free₃ K))) :=
  orderIso (height₃ R K) (on_three R K)


theorem membership (F : Domains X V Y R₀) (s : Function.Surjective F.part)
    (a : Part X) {x : Sites.Shape D} (t : Y.obj x) :
    t ∈ (orderIso F s (subdomains X a)).obj (op x) ↔ (F.part a).has t :=
  Iff.rfl

theorem belowSub {A : Part X} {D : Subfunctor (asFunctor X)}
    (i : subdomains X A ≤ D) : Below A ((subdomains X).symm D) :=
  sub_le.mp (by rw [Equiv.apply_symm_apply]; exact i)

end FullComparison
end
end WeakUnits.Geometry
