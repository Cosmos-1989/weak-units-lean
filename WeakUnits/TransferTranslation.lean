module
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # Transport of a translation witness along a comparison of triangular diagrams -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Translation
open Coordinates (joint base read)
variable {p : Map X A} {q : Map X B} {u : A.obj 0}

theorem transfer_test {r : Map X B} (h : Test p q r u)
    (k : Map X Y) (i : Map A C) (j : SimpIso B Z) (b : Map Z C)
    (v : C.obj 0) (d : i.app u = v) (f g a : Map Y C)
    (l : k.thenMap f = p.thenMap i) (m : k.thenMap g = q.thenMap (j.to.thenMap b))
    (s : k.thenMap a = r.thenMap (j.to.thenMap b)) :
    ∃ (K : Simp) (c e : Map K Z), HEquiv c ∧ HEquiv e ∧
      ∃ z : Map K Y, Homotopic (z.thenMap f) (hold K v) ∧
        Homotopic (z.thenMap g) (c.thenMap b) ∧ Homotopic (z.thenMap a) (e.thenMap b) := by
  obtain ⟨K,w,x,y,t⟩ := h
  subst v
  exact ⟨K,(w.thenMap q).thenMap j.to,(w.thenMap r).thenMap j.to,
    y.comp (.of_iso j),t.comp (.of_iso j),w.thenMap k,
    ((Homotopic.of_eq l).pre w).trans ((x.post i).trans (.of_eq (hold_apply u i))),
    (Homotopic.of_eq m).pre w,(Homotopic.of_eq s).pre w⟩

end Translation
end WeakUnits.Pasting
