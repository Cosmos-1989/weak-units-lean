module
public import WeakUnits.InjectiveFill

@[expose] public section

/-! # Localization at any small family of monomorphisms of simplicial presheaves -/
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

structure Local (T : Pre C) : Prop where
  injective : InjectiveFibrant T
  tests : ∀ i, HEquiv ((J i).inc.into T)

def tests (i : I × Nat) : Test C := Frame.generator (J i.1).inc i.2

abbrev obj := Fill.obj (tests J)
abbrev map (a : Transform X Y) := Fill.map (tests J) a
abbrev η := Fill.η (tests J)

theorem local_obj (X : Pre C) : Local J (obj J X) :=
  ⟨Fill.fibrant _ _, fun i => HEquiv.of_trivial (Frame.criterion _ (J i).mono
    fun n => Fill.extends_all (tests J) X (i,n))⟩

theorem mono (X : Pre C) : Mono (η J X) := Fill.mono _ _

theorem universal (X : Pre C) (p : Local J T) : TrivialFibration ((η J X).into T) :=
  Fill.universal _ X p.injective fun ⟨i,n⟩ => Frame.valid _ (J i).mono p.injective
    ((KanFibration.trivial_iff (kan (J i).mono p.injective)).mpr (p.tests i)) n

theorem functorial :
    ∃ (R : Pre C → Pre C) (F : ∀ {X Y}, Transform X Y → Transform (R X) (R Y))
      (e : ∀ X, Transform X (R X)),
      (∀ X, F (Transform.id X) = Transform.id (R X)) ∧
      (∀ {X Y Z} (f : Transform X Y) (g : Transform Y Z), F (f.thenMap g) = (F f).thenMap (F g)) ∧
      (∀ {X Y} (f : Transform X Y), (e X).thenMap (F f) = f.thenMap (e Y)) ∧
      (∀ X, Mono (e X)) ∧ (∀ X, Local J (R X)) ∧
      ∀ X T, Local J T → TrivialFibration ((e X).into T) :=
  ⟨obj J,Fill.map _,η J,Fill.map_id _,Fill.map_seq _,Fill.natural _,mono J,local_obj J,
    fun X _ => universal J X⟩

end Localization

end
end Entire
end Positive
end WeakUnits.Theta
