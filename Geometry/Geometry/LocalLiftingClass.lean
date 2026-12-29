module
public import Geometry.SolutionFamily
public import WeakUnits.FibrantByLifting

@[expose] public section

/-! # Closure of weak monomorphisms under the lifting operations -/
namespace WeakUnits.Geometry.Sites.Recognition
open CategoryTheory Limits Opposite MorphismProperty
open Theta
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I}

open WeakUnits.Geometry.Recognition
variable (P : Presented I)
open Theta.SmallObject (Lifts)
open Theta.Positive (Theory)

theorem trivial_inverted : (monomorphisms (Full I)).rlp ≤ P.tested := by
  intro X Y f h
  apply (P.read_test _).mpr
  apply P.theory.trivial_local
  intro A B i m
  exact (lift_iff (transform i) f).mp (h _ ((mono_iff _).mpr m))

abbrev acyclic (P : Presented I) := monomorphisms (Full I) ⊓ P.tested

theorem acyclic_iff (f : A ⟶ B) : acyclic P f ↔ Mono f ∧
    ∀ (T : Pre I), P.condition T → Pasting.TrivialFibration ((readMap f).into T) := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,fun _ k => P.theory.local_trivial ((mono_iff _).mp m) ((P.read_test f).mp h) k⟩
  rintro ⟨m,h⟩
  exact ⟨m,(P.read_test f).mpr fun T k => Pasting.HEquiv.of_trivial (h T k)⟩

theorem powers {K : Pasting.Simp} {U V : Pasting.Sub K} (j : Pasting.Below U V)
    {T : Pre I} (k : P.condition T) :
    (acyclic P).rlp (transform (T.varyRight j.embed)) := by
  intro A B i m
  apply (lift_iff _ _).mpr
  exact (SmallObject.lift_iff (readMap i) T j).mp (((acyclic_iff P i).mp m).2 T k j)

theorem closed_class : (acyclic P).rlp.llp ≤ acyclic P := by
  have a : acyclic P ≤ monomorphisms (Full I) := inf_le_left
  have r := (antitone_llp (antitone_rlp a)).trans
    (le_of_eq (by rw [← right,cofibrations]))
  intro A B f h
  refine (acyclic_iff P f).mpr ⟨r _ h,?_⟩
  intro T k K U V j
  exact (SmallObject.lift_iff (readMap f) T j).mpr
    ((lift_iff f (transform (T.varyRight j.embed))).mp (h _ (powers P j k)))

end
end WeakUnits.Geometry.Sites.Recognition
