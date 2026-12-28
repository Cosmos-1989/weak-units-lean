module
public import WeakUnits.RelativeSkeleton
public import WeakUnits.DiagramWeakDetection
public import WeakUnits.KanMonos

@[expose] public section

/-! # A trivial subdiagram remains trivial after adjoining the lower sections -/

namespace WeakUnits.Theta.Basis
open Site SmallObject
open Pasting (HEquiv WeakMap TrivialFibration)
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {A B X Y Z : Pre C} {x : C.Obj} {n : Nat}

variable {u : Transform A B}
open Positive

theorem test (m : Mono u) (w : ∀ x, WeakMap (u.val x)) (k : InjectiveFibrant X) :
    TrivialFibration (u.into X) :=
  Pasting.KanFibration.of_equivalence (Entire.kan m k)
    ((ObjectKan.characterization _).mpr w X k)

theorem join_test (H : Reduction C D) (m : Mono u) (w : ∀ x, WeakMap (u.val x))
    (k : InjectiveFibrant X) : HEquiv ((join H u).into X) := by
  have r : Mono (restrictMap H u) := fun x => m (H.i.obj (H.r.obj x))
  have t : ∀ x, WeakMap (((restrictMap H u).val x)) := fun x => w (H.i.obj (H.r.obj x))
  apply HEquiv.cancel_right (HEquiv.of_trivial
    ((Cobase.pushout (restrictMap H u) (cap H A)).enriched (test r t k)))
  exact (ObjectKan.characterization u).mpr w X k

theorem join_weak (H : Reduction C D) (m : Mono u) (w : ∀ x, WeakMap (u.val x)) :
    ∀ x, WeakMap ((join H u).val x) :=
  (ObjectKan.characterization _).mp fun _ k => join_test H m w k

theorem join_trivial (b : Basis d H) (m : Mono u) (w : ∀ x, WeakMap (u.val x))
    (k : InjectiveFibrant X) : TrivialFibration ((join H u).into X) :=
  test (join_mono b m) (join_weak H m w) k

theorem relative_extension (b : Basis d H) (m : Mono u) (w : ∀ x, WeakMap (u.val x))
    (k : InjectiveFibrant X) (f : Transform A X) (g : Transform (lower H B) X)
    (e : (restrictMap H u).thenMap g = (cap H A).thenMap f) :
    ∃ p : Transform B X, u.thenMap p = f ∧ (cap H B).thenMap p = g := by
  obtain ⟨p,r⟩ := (Pasting.injective_iff _).mpr k (join H u)
    (join_mono b m) (join_weak H m w) (Cobase.glue _ _ _ _ e)
  exact ⟨p,congrArg (fun s => (Cobase.right (restrictMap H u) (cap H A)).thenMap s) r,
    congrArg (fun s => (Cobase.left (restrictMap H u) (cap H A)).thenMap s) r⟩

end
end WeakUnits.Theta.Basis
