module
public import WeakUnits.TransportTranslation

@[expose] public section

/-! # Changing the input and output spaces in the intrinsic translation criterion -/
namespace WeakUnits.Pasting.Translation
variable {X A B C D : Simp} {p : Map X A} {q r : Map X B} {u : A.obj 0}
theorem Test.targets {f : Map A C} {g : Map B D} (a : HEquiv f) (b : HEquiv g) :
    Test p q r u ↔ Test (p.thenMap f) (q.thenMap g) (r.thenMap g) (f.app u) := by
  constructor
  · rintro ⟨K,s,d,e,h⟩
    refine ⟨K,s,?_,e.comp b,h.comp b⟩
    have l := d.post f
    rw [hold_apply] at l
    exact l
  rintro ⟨K,s,d,e,h⟩
  refine ⟨K,s,?_,HEquiv.cancel_right b e,HEquiv.cancel_right b h⟩
  apply cancel a
  rw [hold_apply]
  exact d

end WeakUnits.Pasting.Translation
