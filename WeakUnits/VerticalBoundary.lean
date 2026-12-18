module
public import WeakUnits.SuspendedExtension

@[expose] public section

/-! # Injective lifting with a prescribed point in the base of a family -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
open Pasting.Arc (atEnd Still)
variable {Z : Simp}

open TwoPoints (Fixed)
variable {P Q : Pre C}

def FixedOver (A : Boundary (restrict W X) Z) (z : Z.obj 0) (v : Transform P X) :=
  ∀ {x n} (t : (P.obj x).obj n), (A.proj x).app ((v.val x).app t) = Z.constant z n

def LiftsOver (A : Boundary (restrict W X) Z) : Prop :=
  ∀ {P Q : Pre C} (f : Transform P Q), (∀ y n, Function.Injective (@(f.val y).app n)) →
    (∀ y, VerticalTest (f.val y)) → ∀ (z : Z.obj 0) (v : Transform P X), FixedOver A z v →
      ∃ w : Transform Q X, FixedOver A z w ∧ f.thenMap w = v

theorem over_closed (k : InjectiveFibrant X) (W : Wide C) : LiftsOver (closed W X) := by
  intro P Q f j a z v _
  obtain ⟨w,h⟩ := k f j a v
  exact ⟨w,fun _ => rfl,h⟩

variable {X : Pre (wreath C)} {A : Boundary (restrict W.step X) Z}
    {b : A.Pair 0} {v : Transform P (under X)} {S : Support C}

def objectPair (b : A.Pair 0) (j : Fin 2) := if j.val = 0 then b.left else b.right

theorem at_vertices (i : Fin 2) :
    (A.proj (pt C)).app (objectPair b i) = b.key := by
  unfold objectPair
  split
  · exact b.atLeft
  exact b.atRight

theorem prescribed :
    FixedOver (X := under X) A.suspended b v ↔ Fixed (objectPair b) v := by
  constructor
  · intro h x n t i
    have j : i = 0 ∨ i = 1 := by omega
    rcases j with rfl|rfl
    · exact congrArg Boundary.Pair.left (h t)
    exact congrArg Boundary.Pair.right (h t)
  intro h _ _ t
  exact Boundary.Pair.ext (h t 0) (h t 1)

theorem LiftsOver.next (p : LiftsOver A) (g : A.Good S.wreathSystem) :
    LiftsOver (X := under X) A.suspended := by
  intro P Q f i k b v h
  have t : Fixed (objectPair b) v := prescribed.mp h
  have w : FixedOver A b.key (TwoPoints.push t) := by
    rintro R n (j|⟨j,u⟩)
    · exact (g.allMaps ((wreath C).last R) _).trans
        (((A.proj _).natural (Arrow.drop n) _).trans
          (congrArg (fun z => Z.constant z n) (at_vertices j)))
    exact (g.allMaps (gate R j) _).trans (congrArg Boundary.Pair.key (h u))
  obtain ⟨z,_,e⟩ := p _ (TwoPoints.mono f i) (TwoPoints.local_map f k) _ _ w
  obtain ⟨l,r⟩ := TwoPoints.extend_relative f t z e
  exact ⟨_,prescribed.mpr l,r⟩
end
end Boundary
end Positive
end WeakUnits.Theta
