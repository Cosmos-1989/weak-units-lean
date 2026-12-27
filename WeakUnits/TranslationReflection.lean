module
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # Reflection of the translation test along a map of triangles -/
namespace WeakUnits.Pasting.Translation
open Coordinates (joint)
variable {A B C D X Y : Simp} {p : Map X A} {q r : Map X B}
    {p' : Map Y C} {q' r' : Map Y D} {u : A.obj 0}

/-- On the variable leg one needs an equivalence. On the fixed leg and
    on the middle spaces a commuting map suffices. -/
theorem reflect (e : HEquiv (joint p q)) (e' : HEquiv (joint p' q'))
    (a : Map A C) (b : Map B D) (s : Map X Y)
    (l : p.thenMap a = s.thenMap p') (k : q.thenMap b = s.thenMap q')
    (j : r.thenMap b = s.thenMap r') (w : HEquiv b)
    (t : Test p' q' r' (a.app u)) : Test p q r u := by
  let g := evaluate e u
  have h : Homotopic ((g.thenMap s).thenMap p') (hold B (a.app u)) := by
    change Homotopic (g.thenMap (s.thenMap p')) _
    rw [← l,← hold_apply]
    exact (fixed e u).post a
  have v : HEquiv ((g.thenMap s).thenMap q') := by
    change HEquiv (g.thenMap (s.thenMap q'))
    rw [← k]
    exact HEquiv.transport ((variable_leg e u).post b).symm w
  apply (test_iff e r u).mpr
  apply HEquiv.cancel_right w
  change HEquiv (g.thenMap (r.thenMap b))
  rw [j]
  exact HEquiv.transport ((compare e' (g.thenMap s) h).post r').symm
    (v.comp ((test_iff e' r' _).mp t))

end WeakUnits.Pasting.Translation
