module
public import WeakUnits.TwoOfSix
public import WeakUnits.MarkedIdempotents
public import WeakUnits.SaturationEquivalence

@[expose] public section

/-! # Invertibility witnessed by the two long sides of a three-simplex -/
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

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

abbrev sideAt (X : Pre (wreath C)) (i j : Nat) (h : i ≤ j) (l : j ≤ 3) :
    Map (X.obj (rep C.pt 3)) (arr X) := X.act (ray (allId C.pt 3) i j h l)

def Pattern (X : Pre (wreath C)) (f : (arr X).obj 0) : Prop :=
      ∃ t : (X.obj (rep C.pt 3)).obj 0,
        (sideAt X 1 2 (by decide) (by decide)).app t = f ∧
        (one X).saturation.has ((sideAt X 0 2 (by decide) (by decide)).app t) ∧
        (one X).saturation.has ((sideAt X 1 3 (by decide) (by decide)).app t)

theorem pattern (d : A.Good S.wreathSystem) {f : (arr X).obj 0}
    (h : Invertible A f) : Pattern X f := by
    obtain ⟨g,a⟩ := h
    obtain ⟨t,e⟩ := assemble d
      (triple (K := X.level 0) (x := C.pt) (a := g) (b := f) (c := g) a.backward a.forward)
    have r (i : Fin 3) := (part_adj (K := X.level 0) t i).trans (e _)
    have u : (sideAt X 0 1 (by decide) (by decide)).app t = g := r 0
    have v : (sideAt X 1 2 (by decide) (by decide)).app t = f := r 1
    have w : (sideAt X 2 3 (by decide) (by decide)).app t = g := r 2
    obtain ⟨_,p,h⟩ := a.right
    obtain ⟨_,q,l⟩ := a.left
    have m : Binary A := d.spinal _
    exact ⟨t,v,saturated ((m.compose (segment (X := X) t 0 1 2 (by decide) (by decide)
      (by decide)) p (.of_eq u) (.of_eq v)).trans h),
      saturated ((m.compose (segment (X := X) t 1 2 3 (by decide) (by decide)
      (by decide)) q (.of_eq v) (.of_eq w)).trans l)⟩

theorem pattern_iff (d : A.Good S.wreathSystem) {f : (arr X).obj 0}
    (k : Complete A) : (one X).saturation.has f ↔ Pattern X f := by
  constructor
  · exact fun h => pattern d (Invertible.of_saturated (d.spinal _) (d.endpoints _) h)
  · rintro ⟨t,rfl,a,b⟩
    exact k.contains _ (two_of_six d (segment (X := X) t 0 1 2 (by decide) (by decide)
      (by decide)) (segment (X := X) t 1 2 3 (by decide) (by decide) (by decide))
      (Invertible.of_saturated (d.spinal _) (d.endpoints _) a)
      (Invertible.of_saturated (d.spinal _) (d.endpoints _) b))

end Action
end
end Outer

end Positive
end WeakUnits.Theta
