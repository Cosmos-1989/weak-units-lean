module
public import WeakUnits.DiagramKanModel

@[expose] public section

/-! # Detection of objectwise weak equivalences without fibrancy hypotheses -/

namespace WeakUnits.Theta.Positive
open Site SmallObject Entire
open Pasting (HEquiv KanTest WeakMap)
noncomputable section
variable {C : Cat} {X Y Z T : Pre C}
namespace ObjectKan

open Theory (Pointwise Local)
variable {M : Pre C → Prop}

theorem square {U V : Pre C} {i : Transform X U} {j : Transform Y V}
    {a : Transform X Y} {b : Transform U V} (u : Local M i) (v : Local M j)
    (e : i.thenMap b = a.thenMap j) : Local M b ↔ Local M a := by
  have h (T : Pre C) :
      (b.into T).thenMap (i.into T) = (j.into T).thenMap (a.into T) :=
    congrArg (fun q => q.into T) e
  constructor
  · intro l T k
    apply HEquiv.cancel_left (v _ k)
    rw [← h T]
    exact (l _ k).comp (u _ k)
  intro l T k
  apply HEquiv.cancel_right (u _ k)
  rw [h T]
  exact (v _ k).comp (l _ k)

theorem row_test (P : Theory M) (a : Transform X Y) :
    Local M (Row.fibrantMap (map a)) ↔ Local M a :=
  (square (P.of_pointwise (Row.replace_equiv (obj X)))
    (P.of_pointwise (Row.replace_equiv (obj Y))) (Row.replace_natural (map a))).trans
    (square (fun _ k => universal X (P.fibrant k)) (fun _ k => universal Y (P.fibrant k))
      (natural a))

theorem injective (X : Pre C) : InjectiveFibrant (Row.fibrantModel (obj X)) :=
  Row.replace_fibrant (X := obj X) (fun i => Pasting.Shape.kan (X.obj i))

theorem characterization (a : Transform X Y) :
    Local InjectiveFibrant a ↔ ∀ i, WeakMap (a.val i) := by
  rw [← row_test (Theory.basic C), (Theory.basic C).local_iff (injective X) (injective Y),
    ← detect a]
  exact ⟨fun h i => (Row.replace_iff (map a) i).mp (h i),
    fun h i => (Row.replace_iff (map a) i).mpr (h i)⟩

theorem weak_unit (X : Pre C) (i) : WeakMap (((Theory.basic C).unit X).val i) :=
  (characterization _).mp ((Theory.basic C).unit_local X) i

theorem weak_inverts (P : Theory M) {a : Transform X Y} (w : ∀ i, WeakMap (a.val i)) :
    Local M a := fun _ h => (characterization a).mpr w _ (P.fibrant h)

end ObjectKan
end
end WeakUnits.Theta.Positive
