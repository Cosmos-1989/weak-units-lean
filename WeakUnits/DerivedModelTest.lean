module
public import WeakUnits.DiagramWeakDetection

@[expose] public section

/-! # Recognizing the local homotopy types on arbitrary presheaves -/

namespace WeakUnits.Theta.Positive
open Site SmallObject Entire
open Pasting (HEquiv KanTest WeakMap)
noncomputable section
variable {C : Cat} {X Y Z T : Pre C}
namespace Theory
variable {M : Pre C → Prop} (P : Theory M)

def Weak (a : Transform X Y) := ∀ i, WeakMap (a.val i)

theorem Weak.test {a : Transform X Y} (h : Weak a) (i) :
    KanTest (a.val i) := (Pasting.weakMap_iff _).mp (h i)

theorem weak_natural {a : Transform X Y} (w : Weak a) :
    Weak (P.unit X) ↔ Weak (P.unit Y) := by
  have m := (P.detects a).mp (ObjectKan.weak_inverts P w)
  have e (i) : ((P.unit X).val i).thenMap ((P.map a).val i) =
      (a.val i).thenMap ((P.unit Y).val i) :=
    congrArg (fun t => Transform.val t i) (P.natural a)
  constructor
  · intro k i
    apply (Pasting.weakMap_iff _).mpr
    apply KanTest.cancel_left (w.test i)
    rw [← e]
    exact KanTest.comp (k.test i) (KanTest.of_equiv (m i))
  intro k i
  apply (Pasting.weakMap_iff _).mpr
  apply KanTest.cancel_right (KanTest.of_equiv (m i))
  rw [e]
  exact KanTest.comp (w.test i) (k.test i)

theorem weak_injective (h : InjectiveFibrant X) : Weak (P.unit X) ↔ M X :=
  Iff.trans (b := Pointwise (P.unit X))
    ⟨fun k i => KanTest.detect (k.test i) (object_kan h i)
        (object_kan (P.fibrant (P.model _)) i),
      fun t i => (Pasting.weakMap_iff _).mpr (KanTest.of_equiv (t i))⟩ (P.unit_iff h)

/-- Any injectively fibrant representative gives the same test. -/
theorem weak_rep {a : Transform X Y} (w : Weak a) (k : InjectiveFibrant Y) :
    Weak (P.unit X) ↔ M Y := (P.weak_natural w).trans (P.weak_injective k)

theorem weak_basic (X : Pre C) :
    Weak (P.unit X) ↔ M ((basic C).obj X) :=
  P.weak_rep (a := (basic C).unit X) (ObjectKan.weak_unit X) ((basic C).model _)

theorem weak_exists (X : Pre C) :
    Weak (P.unit X) ↔ ∃ (Y : Pre C) (a : Transform X Y), Weak a ∧ M Y := by
  refine ⟨fun h => ⟨_,_,h,P.model X⟩,?_⟩
  rintro ⟨Y,a,w,k⟩
  exact (P.weak_rep w (P.fibrant k)).mpr k

end Theory
end
end WeakUnits.Theta.Positive
