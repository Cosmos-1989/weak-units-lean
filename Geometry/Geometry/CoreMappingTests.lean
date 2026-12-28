module
public import Geometry.PushoutPresheaves

@[expose] public section

/-! # The Segal test on Mathlib simplicial presheaves over a site with cores -/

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

abbrev coreObject (S : Support C) (x : C.Obj) := simplicial (Entire.Segal.cores S x).src
abbrev shapeObject (S : Support C) (x : C.Obj) := simplicial (Entire.Segal.cores S x).dst

def core (S : Support C) (x : C.Obj) : coreObject S x ⟶ shapeObject S x :=
  transform (Entire.Segal.cores S x).inc

theorem core_mono (S : Support C) (x : C.Obj) : CategoryTheory.Mono (core S x) :=
  (mono_iff _).mpr (Entire.Segal.cores S x).mono

def Local (S : Support C) (T : Full C) : Prop :=
  Fibrant T ∧ ∀ x, Small.Trivial (pre (core S x) T)

theorem local_iff (S : Support C) (T : Full C) :
    Local S T ↔ SegalFibrant S (read T) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(fibrant_iff _).mp h,fun x => (Entire.Core.restrict_iff _).mp
      ((Small.trivial_iff _).mp (k x))⟩
  intro a
  exact ⟨(fibrant_iff _).mpr a.injective,fun x =>
    (Small.trivial_iff _).mpr ((Entire.Core.restrict_iff _).mpr (a.core x))⟩

/-- Restriction along a Segal equivalence is a weak equivalence on
the simplicial mapping spaces into every injectively fibrant Segal target. -/
def equivalences (S : Support C) : MorphismProperty (Full C) :=
  fun _ _ a => ∀ T, Local S T → Small.weak (pre a T)

theorem tested (a : F ⟶ G) :
    equivalences S a ↔ ∀ T, Local S T → Large.IsHomotopyEquivalence (pre a T) :=
  forall_congr' fun _ => forall_congr' fun h =>
    Small.weak_between _ (Fibrant.mapping h.1 G) (Fibrant.mapping h.1 F)

theorem read_test (a : F ⟶ G) :
    equivalences S a ↔ ∀ T, SegalFibrant S T → Pasting.HEquiv ((readMap a).into T) := by
  rw [tested]
  exact ⟨fun h T k => Small.equivalence.mp (h (simplicial T) ((local_iff _ _).mpr k)),
    fun h T k => Small.equivalence.mpr (h _ ((local_iff _ _).mp k))⟩

theorem detects (S : Support C) (a : F ⟶ G) :
    equivalences S a ↔ ∀ x, Pasting.HEquiv ((Entire.Segal.map S (readMap a)).val x) :=
  (read_test _).trans (Entire.Segal.detects S _)

end SegalSpace
end
end WeakUnits.Geometry.Sites
