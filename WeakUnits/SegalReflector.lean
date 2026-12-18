module
public import WeakUnits.InjectiveLocalization

@[expose] public section

/-! # Segalification on a site with specified cores -/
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

namespace Segal
variable (S : Support C)

def cores (x : C.Obj) : Test C :=
  ⟨_,_,Core.partMap (top (S.core x)),Core.mono _⟩

theorem local_iff (T : Pre C) : Localization.Local (cores S) T ↔ SegalFibrant S T := by
  constructor
  · intro p
    exact ⟨p.injective,fun x => (Core.restrict_iff _).mp
      ((KanFibration.trivial_iff (kan (cores S x).mono p.injective)).mpr (p.tests x))⟩
  exact fun k => ⟨k.injective,fun x => HEquiv.of_trivial ((Core.restrict_iff _).mpr (k.core x))⟩

abbrev obj := Localization.obj (cores S)
abbrev map (a : Transform X Y) := Localization.map (cores S) a
abbrev η := Localization.η (cores S)

theorem fibrant (X : Pre C) : SegalFibrant S (obj S X) :=
  (local_iff S _).mp (Localization.local_obj _ _)

theorem mono (X : Pre C) : Mono (η S X) := Localization.mono _ _

theorem universal (X : Pre C) (k : SegalFibrant S T) : TrivialFibration ((η S X).into T) :=
  Localization.universal _ _ ((local_iff _ _).mpr k)

theorem natural (a : Transform X Y) : (η S X).thenMap (map S a) = a.thenMap (η S Y) :=
  Fill.natural _ _

end Segal

end
end Entire
end Positive
end WeakUnits.Theta
