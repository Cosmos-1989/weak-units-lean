module
public import WeakUnits.CotensorSquare

@[expose] public section

/-! # Functorial attachment with enriched lifting, for any small family of monomorphisms -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

/-- A functorial small-object construction with prescribed fillers,
natural in the initial diagram, and its enriched lifting property. -/
theorem functorial (J : I → Test C) :
    ∃ (R : Pre C → Pre C)
      (r : ∀ {X Y}, Transform X Y → Transform (R X) (R Y))
      (e : ∀ X, Transform X (R X))
      (s : ∀ {X} (i : I), Transform (J i).src (R X) → Transform (J i).dst (R X)),
      (∀ X, r (Transform.id X) = Transform.id (R X)) ∧
      (∀ {X Y Z} (f : Transform X Y) (g : Transform Y Z), r (f.thenMap g) = (r f).thenMap (r g)) ∧
      (∀ {X Y} (f : Transform X Y), (e X).thenMap (r f) = f.thenMap (e Y)) ∧
      (∀ X, Mono (e X)) ∧
      (∀ X i (a : Transform (J i).src (R X)), (J i).inc.thenMap (s i a) = a) ∧
      (∀ {X Y} (f : Transform X Y) i (a : Transform (J i).src (R X)),
        (s i a).thenMap (r f) = s i (a.thenMap (r f))) ∧
      (∀ X {Y Z} (p : Transform Y Z), (∀ i, Lifts (J i).inc p) → Lifts (e X) p) ∧
      (∀ X T, (∀ i, Pasting.TrivialFibration ((J i).inc.into T)) →
        Pasting.TrivialFibration ((e X).into T)) :=
  ⟨free J,map J,unit J,fun _ a => extend a,map_id J,map_seq J,natural J,unit_mono J,
    fun _ _ a => Raw.restrict_cell (Raw.valid a),fun f _ a => preserve f a,
    fun X {_ _} _ => free_lifts J X,free_trivial J⟩

end
end SmallObject
end WeakUnits.Theta
