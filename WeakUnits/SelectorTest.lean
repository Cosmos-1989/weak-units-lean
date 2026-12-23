module
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # Testing translation along a contractible parameter

The leg varying in the other argument can be any product chart. This gives
the same test for every map selecting the given component. -/
namespace WeakUnits.Pasting.Translation
open Theta (times)
open Coordinates (joint base read)
variable {A B J K X : Simp} {p : Map X A} {q r : Map X B} {u : A.obj 0}

theorem test_selector (e : HEquiv (joint p q)) (s : Map K X)
    (l : Homotopic (s.thenMap p) (hold K u)) (a : HEquiv (s.thenMap q)) :
    Test p q r u ↔ HEquiv (s.thenMap r) := by
  constructor
  · intro t
    exact HEquiv.transport ((compare e s l).post r).symm
      (a.comp ((test_iff e r u).mp t))
  exact fun b => ⟨K,s,l,a,b⟩

def IsPoint (J : Simp) : Prop := HEquiv (hold J (A := discrete Unit) ())

theorem IsPoint.hom (e : IsPoint J) (z : J.obj 0) (j : Map K J) :
    Homotopic j (hold K z) := cancel e (.refl _)

theorem IsPoint.read (e : IsPoint J) (z : J.obj 0) (B : Simp) :
    HEquiv (Coordinates.read J B) :=
  ⟨joint (hold B z) (identity B), (paired (e.hom z (base J B)) (Coordinates.read J B)).symm,
    .refl _⟩

theorem IsPoint.forget (e : IsPoint J) (z : J.obj 0)
    {j : Map K J} {b : Map K B} (k : HEquiv (joint j b)) : HEquiv b :=
  k.comp (e.read z B)

theorem product_test (e : HEquiv (joint p q)) (s : Map K X) (j : Map K J)
    (t : Map J A) (z : J.obj 0) (h : IsPoint J)
    (w : A.cls (t.app z) = A.cls u) (a : s.thenMap p = j.thenMap t)
    (b : HEquiv (joint j (s.thenMap q))) : Test p q r u ↔ HEquiv (s.thenMap r) := by
  refine test_selector e s ?_ (h.forget z b)
  rw [a]
  have l := (h.hom z j).post t
  rw [hold_apply] at l
  exact l.trans (hold_path K w)

end WeakUnits.Pasting.Translation
