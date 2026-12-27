module
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # Images of witnesses for the two translations -/

namespace WeakUnits.Pasting.Translation
variable {A B C D X Y : Simp} {p : Map X A} {q r : Map X B}
    {p' : Map Y C} {q' r' : Map Y D} {u : A.obj 0}

/-- A witness to invertible translation pushes forward directly.
No choice of an inverse to the comparison of triangles is needed. -/
theorem forward (a : Map A C) (b : Map B D) (s : Map X Y)
    (l : p.thenMap a = s.thenMap p') (k : q.thenMap b = s.thenMap q')
    (j : r.thenMap b = s.thenMap r') (w : HEquiv b)
    (t : Test p q r u) : Test p' q' r' (a.app u) := by
  obtain ⟨K,v,h,e,f⟩ := t
  refine ⟨K,v.thenMap s,?_,?_,?_⟩
  · change Homotopic (v.thenMap (s.thenMap p')) _
    rw [← l,← hold_apply]
    exact h.post a
  · change HEquiv (v.thenMap (s.thenMap q'))
    rw [← k]
    exact e.comp w
  change HEquiv (v.thenMap (s.thenMap r'))
  rw [← j]
  exact f.comp w

end WeakUnits.Pasting.Translation
