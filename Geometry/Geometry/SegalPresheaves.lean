module
public import Geometry.CoreMappingTests
public import Geometry.PresheafLocalization

@[expose] public section

/-! # Segalification as localization of the ambient presheaf quasicategory -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {C : Theta.Cat} {F G H K L : Full C} {X Y Z R : Pre C}
variable {a : F ⟶ G} {b : F ⟶ H} {c : G ⟶ K} {d : H ⟶ K}

open Theta.Positive
variable {S : Support C}
namespace SegalSpace

def theory (S : Support C) : Theory (SegalFibrant S) where
  Key := C.Obj × ℕ
  test i := Entire.Core.test S i.1 i.2
  fibrant k := k.injective
  valid k i := Entire.Core.valid S k i.1 i.2
  criterion k l := Entire.Core.criterion S k (fun x m => l (x,m))

def presentation (S : Support C) : Presented C where
  models := Local S
  condition := SegalFibrant S
  theory := theory S
  agrees := ⟨local_iff S,fun h => h.1⟩

theorem replacement_test (S : Support C) (a : F ⟶ G) :
    equivalences S a ↔ pointwise C ((presentation S).replacement.map a) :=
  (presentation S).detect a

theorem on_objects (S : Support C) (u : Local S F) (v : Local S G) (a : F ⟶ G) :
    equivalences S a ↔ pointwise C a :=
  (presentation S).on_models a u v

theorem core_trivial (S : Support C) (x : C.Obj) : equivalences S (core S x) :=
  (read_test _).mpr (fun _ k =>
    Pasting.HEquiv.of_trivial ((Entire.Core.restrict_iff _).mpr (k.core x)))

open scoped WeakUnits.Geometry.Sites WeakUnits.Geometry.Sites.Presented

theorem localization (S : Support C) :
    Joyal.Marked.IsLocalization
      (WeakUnits.Geometry.Localization.onArrows (presentation S).mappingTests)
      (presentation S).projectTypes :=
  (presentation S).localization

theorem complete_segal (n : ℕ) :
    ∀ T, (Presented.completeTheta n).models T → (presentation (Support.thetaSystem n)).models T :=
  fun T h => (local_iff _ _).mpr ((complete_iff T).mp h).fibrant

theorem completion {n : ℕ} {U V : Full (theta n)} {f : U ⟶ V}
    (h : equivalences (Support.thetaSystem n) f) : (Presented.completeTheta n).tested f :=
  fun T k => h T (complete_segal n T k)

theorem completion_localization (n : ℕ) :
    Joyal.Marked.IsLocalization
      (WeakUnits.Geometry.Localization.onArrows (WeakUnits.Geometry.Localization.reflected
        (Presented.reflectModels (presentation (Support.thetaSystem n)) (Presented.completeTheta n))))
      (Presented.nestedProjection (complete_segal n)) :=
  Presented.nested_localization (complete_segal n)

end SegalSpace
end
end WeakUnits.Geometry.Sites
