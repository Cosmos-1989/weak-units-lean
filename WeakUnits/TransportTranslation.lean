module
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # Transport the translation test along any equivalence of the triangle spaces -/

namespace WeakUnits.Pasting.Translation
variable {A B X Y : Simp} {p : Map X A} {q r : Map X B} {u : A.obj 0}

theorem Test.pullback {f : Map Y X} (e : HEquiv f) :
    Test (f.thenMap p) (f.thenMap q) (f.thenMap r) u ↔ Test p q r u := by
  constructor
  · rintro ⟨K,s,b,c,d⟩
    exact ⟨K,s.thenMap f,b,c,d⟩
  rintro ⟨K,s,b,c,d⟩
  obtain ⟨g,_,fg⟩ := e
  have t := fg.pre s
  exact ⟨K,s.thenMap g,(t.post p).trans b,HEquiv.transport (t.post q).symm c,
    HEquiv.transport (t.post r).symm d⟩

theorem Test.transfer {f : Map Y X} (e : HEquiv f)
    {b : Map Y A} {c d : Map Y B} (l : f.thenMap p = b)
    (m : f.thenMap q = c) (n : f.thenMap r = d) :
    Test b c d u ↔ Test p q r u := by
  subst b c d
  exact Test.pullback e

end WeakUnits.Pasting.Translation
