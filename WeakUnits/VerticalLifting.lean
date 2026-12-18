module
public import WeakUnits.VerticalProducts

@[expose] public section

/-! # Lifting a monic vertical test in the map presentation -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

theorem KanFibration.lift_monic {p : Map X Y} (k : KanFibration p)
    {i : Map A B} (m : ∀ n, Function.Injective (@i.app n)) (v : Theta.VerticalTest i)
    (a : Map A X) (b : Map B Y) (e : a.thenMap p = i.thenMap b) :
    ∃ r : Map B X, i.thenMap r = a ∧ r.thenMap p = b := by
  let pick {n} (t : B.obj n) (h : i.range.has t) : A.obj n :=
    Classical.choose (show ∃ x, i.app x = t from h)
  have at_pick {n} (t : B.obj n) (h : i.range.has t) : i.app (pick t h) = t :=
    Classical.choose_spec (show ∃ x, i.app x = t from h)
  let u : PartialMap i.range X :=
    ⟨fun t h => a.app (pick t h),fun f t h => (congrArg a.app (m _
      ((at_pick _ (i.range.stable f h)).trans ((congrArg (B.act f) (at_pick t h).symm).trans
        (i.natural f (pick t h)).symm)))).trans (a.natural f _)⟩
  let j : Below i.range (full B) := fun _ _ => trivial
  obtain ⟨l,s,r⟩ := k j (Boxes.total v) u b.partial (PartialMap.ext fun t h =>
    (congrArg (fun q => Map.app q (pick t h)) e).trans (congrArg b.app (at_pick t h)))
  exact ⟨l.global,Map.ext fun t => (val_eq s _ ⟨t,rfl⟩).trans
    (congrArg a.app (m _ (at_pick _ ⟨t,rfl⟩))),Map.ext fun t => val_eq r t trivial⟩

end WeakUnits.Pasting
