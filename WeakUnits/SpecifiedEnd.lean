module
public import WeakUnits.EndLifting

@[expose] public section

/-! # Filling a homotopy end over a specified family

The lifting condition need only hold over the given base at the composite
of each string. It imposes no condition at pairs of objects with no arrow.
-/
namespace WeakUnits.Bar.Bifunctor.Square
open Ordinary Pasting Pasting.Skeleta
variable {J : Category.{0,0}} {X : Simp} {U V : Sub X}
  {E F : Bifunctor J} {f : NatMap E F} {u : Below U V}

def Extends {A B : Simp} (r : Map A B) (u : Below U V) (n : Nat)
    (top : PartialMap (inner U n) A) (base : PartialMap (inner V n) B) : Prop :=
  ∀ t : PartialMap ((sides V n).union (inner U n)) A,
    t.restr (Sub.second _ _) = top → t.post r = base.restr (frame u n) →
      ∃ s : PartialMap (inner V n) A, s.restr (frame u n) = t ∧ s.post r = base

theorem specified (s : Square f u)
    (k : ∀ {n} (p : String J n), Extends (f.on p) u n
      (provided s.top p) (provided s.base p)) :
    ∃ z : Family E V,
      (∀ {n} (p : String J n) t h, z.val p t (u t h) = s.top.val p t h) ∧
      (∀ {n} (p : String J n) t h, (f.on p).app (z.val p t h) = s.base.val p t h) := by
  have r : s.bundle.Fills := by
    intro n q p d
    obtain ⟨t,i,j⟩ := k p (s.rim p q)
      (PartialMap.ext fun t w => PartialMap.second _ _ (s.same p q) t w) (s.square p q)
    exact ⟨Fill.chart (s := s) (p := p) (q := q) ⟨t,i,j⟩ d⟩
  let z := Bundle.assemble r
  exact ⟨⟨fun p => (z.val p trivial).val,
    fun v p t h => z.ok v p trivial _ HEq.rfl t h⟩,fun p => (z.val p trivial).agree,
      fun p => (z.val p trivial).over⟩

end WeakUnits.Bar.Bifunctor.Square
