module
public import WeakUnits.GraphTranslation

@[expose] public section

/-! # Evaluating translations by inverting any Segal equivalence -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Translation
open Coordinates (joint base read)
variable {p : Map X A} {q : Map X B} {u : A.obj 0}

noncomputable def evaluate (e : HEquiv (joint p q)) (u : A.obj 0) : Map B X :=
  (joint (hold B u) (identity B)).thenMap e.choose

theorem fixed (e : HEquiv (joint p q)) (u : A.obj 0) :
    Homotopic ((evaluate e u).thenMap p) (hold B u) :=
  (e.choose_spec.2.pre (joint (hold B u) (identity B))).post (base A B)

theorem variable_leg (e : HEquiv (joint p q)) (u : A.obj 0) :
    Homotopic ((evaluate e u).thenMap q) (identity B) :=
  (e.choose_spec.2.pre (joint (hold B u) (identity B))).post (read A B)

theorem compare (e : HEquiv (joint p q)) (s : Map K X)
    (l : Homotopic (s.thenMap p) (hold K u)) :
    Homotopic s ((s.thenMap q).thenMap (evaluate e u)) := by
  apply cancel e
  exact (paired l (s.thenMap q)).trans
    (e.choose_spec.2.pre (joint (hold K u) (s.thenMap q))).symm

theorem test_iff (e : HEquiv (joint p q)) (r : Map X B) (u : A.obj 0) :
    Test p q r u ↔ HEquiv ((evaluate e u).thenMap r) := by
  constructor
  · rintro ⟨K,s,l,b,c⟩
    exact HEquiv.cancel_left b (HEquiv.transport ((compare e s l).post r) c)
  intro h
  have k : HEquiv (identity B) := ⟨identity B,.refl _,.refl _⟩
  exact ⟨B,evaluate e u,fixed e u,HEquiv.transport (variable_leg e u).symm k,h⟩

def exchange (A B : Simp) : SimpIso (times A B) (times B A) where
  to := ⟨Prod.swap,fun _ _ => rfl⟩
  inv := ⟨Prod.swap,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

theorem flip (e : HEquiv (joint p q)) : HEquiv (joint q p) :=
  e.comp (.of_iso (exchange A B))

noncomputable def multiply (e : HEquiv (joint p q)) (r : Map X C) : Map (times A B) C :=
  e.choose.thenMap r

theorem result (e : HEquiv (joint p q)) (r : Map X C) (x : X.obj 0) :
    C.cls ((multiply e r).app (p.app x,q.app x)) = C.cls (r.app x) :=
  (e.choose_spec.1.post r).vertices x

end Translation
end WeakUnits.Pasting
