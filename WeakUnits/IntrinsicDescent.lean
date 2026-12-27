module
public import WeakUnits.ImageRecursive
public import WeakUnits.IntrinsicRecovery

@[expose] public section

/-! # A cellwise criterion for passage through a strict cover -/

namespace WeakUnits.Cells.Native.FourNerve

/-- Invariance under surjective strict covers with bijective top fibres. -/
theorem intrinsic_cover {A B : Four.{0}} (f : StrictMap A B)
    (h : Function.Surjective f.obj) (p : ∀ w, Function.Surjective (f.one.val w))
    (q : ∀ w, Function.Surjective (f.two.val w)) (r : ∀ w, Function.Surjective (f.three.val w))
    (s : ∀ w, Function.Injective (f.four.val w) ∧ Function.Surjective (f.four.val w)) :
    (Intrinsic A ↔ Intrinsic B) ∧ StrictMap.Unital f ∧ (Intrinsic B → StrictMap.Weak f) := by
  have c : Theta.Indexed.CoversAll f := ⟨⟨h,p,q,r⟩,s⟩
  exact ⟨(intrinsic_iff A).trans (c.recursive_iff.trans (intrinsic_iff B).symm),
    c.unital,fun b => c.weak b.recursive.coherent⟩

end WeakUnits.Cells.Native.FourNerve
