module
public import WeakUnits.InjectiveLocalization
public import WeakUnits.ChosenExtensions

@[expose] public section

/-! # Prescribed local fillers, strictly natural under all maps of inputs -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Localization
variable {I : Type} (J : I → Test C)

def family : I ⊕ I × Nat → Test C
  | .inl i => J i
  | .inr p => tests J p

theorem valid (k : Local J T) (p : I ⊕ I × Nat) :
    TrivialFibration ((family J p).inc.into T) := by
  have t (i : I) : TrivialFibration ((J i).inc.into T) :=
    (KanFibration.trivial_iff (kan (J i).mono k.injective)).mpr (k.tests i)
  rcases p with i|⟨i,m⟩
  · change TrivialFibration ((J i).inc.into T)
    exact t i
  change TrivialFibration ((Frame.generator (J i).inc m).inc.into T)
  exact Frame.valid _ (J i).mono k.injective (t i) m

theorem closed (X : Pre C) : Local J (Fill.obj (family J) X) :=
  ⟨Fill.fibrant _ _, fun i => HEquiv.of_trivial (Frame.criterion _ (J i).mono
    fun m => Fill.extends_all (family J) X (.inr (i,m)))⟩

theorem with_fillers :
    ∃ (R : Pre C → Pre C) (F : ∀ {X Y}, Transform X Y → Transform (R X) (R Y))
      (e : ∀ X, Transform X (R X))
      (s : ∀ {X} (i : I), Transform (J i).src (R X) → Transform (J i).dst (R X)),
      (∀ X, F (Transform.id X) = Transform.id (R X)) ∧
      (∀ {X Y Z} (f : Transform X Y) (g : Transform Y Z), F (f.thenMap g) = (F f).thenMap (F g)) ∧
      (∀ {X Y} (f : Transform X Y), (e X).thenMap (F f) = f.thenMap (e Y)) ∧
      (∀ X, Mono (e X)) ∧ (∀ X, Local J (R X)) ∧
      (∀ X i (a : Transform (J i).src (R X)), (J i).inc.thenMap (s i a) = a) ∧
      (∀ {X Y} (f : Transform X Y) i (a : Transform (J i).src (R X)),
        (s i a).thenMap (F f) = s i (a.thenMap (F f))) ∧
      ∀ X T, Local J T → TrivialFibration ((e X).into T) :=
  ⟨Fill.obj (family J),Fill.map _,Fill.η _,fun i => Fill.choose (family J) (.inl i),
    Fill.map_id _,Fill.map_seq _,Fill.natural _,Fill.mono _,closed J,
    fun _ i => Fill.restrict_choice (family J) (.inl i),
    fun f i => Fill.preserved (family J) f (.inl i),
    fun _ _ k => Fill.universal _ _ k.injective (valid J k)⟩

end Localization

end
end Entire
end Positive
end WeakUnits.Theta
