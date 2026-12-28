module
public import WeakUnits.BoundedCylinders
public import WeakUnits.SegalPresentation

@[expose] public section

/-! # Complete Segal spaces tested by a single small family -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

theorem restriction_iff {A : Space.{0} n} (U : Part A) (Z : Space.{u} n) :
    Trivial (Kan.restrict (incl U) Z) ↔
      ∀ t : Panel 0, Extends (box (side n t.part) U) Z := by
  refine ⟨fun d t => restrict_box.mp d t.part,fun h => trivial_iff.mpr ?_⟩
  exact fun t => side_lift (transpose_lift (box_lift (h t)))

def Complete (Z : Space.{u} 1) : Prop :=
  Fibrant Z ∧ (∀ m, Trivial (Kan.restrict (incl (CSS.spine m)) Z)) ∧
    Trivial (Kan.restrict (incl CSS.origin) Z)

theorem large (Z : Space.{1} 1) : CSS.Complete Z ↔ Complete Z := CSS.tests Z

abbrev Index := (Fin 2 × Panel 1) ⊕ (Option Nat × Panel 0)

def tests : Index → Test 1
  | .inl (i,t) => ⟨_,tube t.part i⟩
  | .inr (some m,t) => ⟨_,box (side 1 t.part) (CSS.spine m)⟩
  | .inr (none,t) => ⟨_,box (side 1 t.part) CSS.origin⟩

theorem complete_iff (X : Space.{u} 1) :
    Complete X ↔ ∀ i, Extends (tests i).face X := by
  constructor
  · rintro ⟨a,b,c⟩ (⟨i,t⟩|⟨_|m,t⟩)
    · exact (fibrant_iff X).mp a i t
    · exact (restriction_iff _ X).mp c t
    · exact (restriction_iff _ X).mp (b m) t
  exact fun h => ⟨(fibrant_iff X).mpr fun i t => h (.inl (i,t)),
    fun m => (restriction_iff _ X).mpr fun t => h (.inr (some m,t)),
    (restriction_iff _ X).mpr fun t => h (.inr (none,t))⟩

end
end WeakUnits.Rezk.Kan.Basis
