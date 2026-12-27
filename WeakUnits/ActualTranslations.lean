module
public import WeakUnits.CompositionAt

@[expose] public section

/-! # Translations by a cell evaluated on realized composition maps -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

open Cells
variable {B : Type} {d directions : Nat} {S : Signature B d directions} {U : Layer S}
  {L : Layer U.next} {i : Fin directions} {hi : i.val = d} {R : Parallel L} {a : B} {x y z : U.X a}

namespace Comparison
variable (M : Comparison A L i hi)

open Action
variable {J : Support C}

abbrev Room (x y : U.X a) := hom X (M.point x) (M.point y)

abbrev Product (x y z : U.X a) :=
  Transform ((M.Room x y).prod (M.Room y z)) (M.Room x z)

abbrev translateLeft (s : Cells.Hom L x x) (y : U.X a) (f : M.Product x x y) :=
  ((Action.left (M.labelled s) (M.point y)).pair (keep (M.Room x y))).thenMap f

abbrev translateRight (s : Cells.Hom L x x) (y : U.X a) (f : M.Product y x x) :=
  ((keep (M.Room y x)).pair (Action.right (M.point y) (M.labelled s))).thenMap f

def IdClass {D : Pre C} (f : Transform D D) :=
  (D.maps D).cls f.plain = (D.maps D).cls (keep D).plain

def Unital :=
  ∀ a (x : U.X a), ∃ s : Cells.Hom L x x, M.Connected (Cells.times L i hi s s) s ∧
    ∀ y : U.X a,
      (∀ f : M.Product x x y, Computes (X := X) (a := M.point x) (b := M.point x)
        (c := M.point y) f → IdClass (M.translateLeft s y f)) ∧
      (∀ g : M.Product y x x, Computes (X := X) (a := M.point y) (b := M.point x)
        (c := M.point x) g → IdClass (M.translateRight s y g))

theorem unital (b : M.RealUnits R) (k : ∀ a (x y : U.X a), InjectiveFibrant (M.Room x y)) :
    M.Unital := by
  intro a x
  obtain ⟨s,h⟩ := b.2.1 a x
  refine ⟨s,h.1,fun y => ?_⟩
  have v := (b.2.2 a x s).2 h (M.point y)
  exact ⟨fun _ e => e.identity (k a x y) _ _ v.1,fun _ e => e.identity (k a y x) _ _ v.2⟩

def Paired :=
  ∀ {j a b c} (p : S.P j a b c) (x : U.X a) (y : U.X b)
    (s : Cells.Hom L x x) (t : Cells.Hom L y y), M.WeakUnit s → M.WeakUnit t →
      M.WeakUnit (x := U.op p x y) (L.op (.low p x x y y) s t)

theorem paired (b : M.RealUnits R) (k : CompatibleUnits L i hi R) : M.Paired :=
  fun p x y s t h l => ((b.2.2 _ _ _).1).mpr
    (k p x y s t ((b.2.2 _ _ _).1.mp h) ((b.2.2 _ _ _).1.mp l))
end Comparison
end
end Outer

end Positive
end WeakUnits.Theta
