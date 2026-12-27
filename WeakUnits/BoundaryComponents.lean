module
public import WeakUnits.HigherBoundaries
public import WeakUnits.ProductComponents

@[expose] public section

/-! # Connected boundaries and unique components of extensions -/

namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
variable {p : Map X Y}

def FillAbove (r : Nat) (X : Simp) : Prop :=
  ∀ n, r ≤ n → ∀ a : PartialMap (boundary n) X,
    ∃ b : PartialMap (full (simplex n)) X, b.restr (attachBoundary n) = a

def spell (x : X.obj n) : PartialMap (full (simplex n)) X where
  val u _ := X.act u x
  natural u v _ := (X.comp u v x).symm

theorem constant_on_disk {I : Type} (b : PartialMap (full (simplex n)) (discrete I))
    (u : Arrow m n) : b.val u trivial = b.val (Arrow.ident n) trivial :=
  b.natural u (Arrow.ident n) trivial

theorem constant_on_boundary {I : Type} (d : 2 ≤ n)
    (a : PartialMap (boundary n) (discrete I))
    (u : Arrow m n) (h : (boundary n).has u) :
    a.val u h = a.val (Arrow.pick 0) (on_boundary 2 n d (by decide) _ trivial) := by
  let i : Fin (n+1) := ⟨u.first,Nat.lt_succ_of_le (u.bound _ _)⟩
  let w := Arrow.fromZero i
  have l : (boundary n).has w := on_boundary 2 n d (by decide) w trivial
  exact (a.natural (Arrow.pick 0) u h).symm.trans
    ((a.natural (const 1 0) w l).trans (a.natural (const 0 0) w l).symm)

theorem fill_of_truncated (h : Truncated X) : FillAbove 2 X := by
  intro n d a
  let c := (a.post X.quotient).val (Arrow.pick 0) (on_boundary 2 n d (by decide) _ trivial)
  let b : PartialMap (full (simplex n)) (discrete X.components) :=
    ⟨fun _ _ => c,fun _ _ _ => rfl⟩
  obtain ⟨v,e,_⟩ := h (attachBoundary n) a b
    (PartialMap.ext fun u j => constant_on_boundary d (a.post X.quotient) u j)
  exact ⟨v,e⟩

theorem quotient_of_fill (h : FillAbove 2 X) (d : 2 ≤ n) :
    Lifts X.quotient (attachBoundary n) := by
  intro a b e
  obtain ⟨v,w⟩ := h n d a
  have eq : (v.post X.quotient).restr (attachBoundary n) = b.restr (attachBoundary n) :=
    (congrArg (fun t => t.post X.quotient) w).trans e
  have l := val_eq eq (Arrow.pick 0) (on_boundary 2 n d (by decide) _ trivial)
  refine ⟨v,w,PartialMap.ext fun t _ => ?_⟩
  exact (constant_on_disk _ t).trans ((constant_on_disk (v.post X.quotient)
    (Arrow.pick 0)).symm.trans (l.trans ((constant_on_disk b (Arrow.pick 0)).trans
      (constant_on_disk b t).symm)))

end Skeleta
end WeakUnits.Pasting
