module
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # Translation at a vertex computes the class of the opposite triangle side -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Translation
open Coordinates (joint base read)
variable {p : Map X A} {q : Map X B} {u : A.obj 0}

theorem value (e : HEquiv (joint p q)) (r : Map X C)
    (u : A.obj 0) (v : B.obj 0) (t : X.obj 0) (l : p.app t = u) (s : q.app t = v) :
    C.cls ((multiply e r).app (u,v)) = C.cls (r.app t) := by
  subst u v
  exact result e r t

theorem evaluation (e : HEquiv (joint p q)) (r : Map X C)
    (u : A.obj 0) (v : B.obj 0) (t : X.obj 0) (l : p.app t = u) (s : q.app t = v) :
    C.cls (((evaluate e u).thenMap r).app v) = C.cls (r.app t) := by
  change C.cls ((multiply e r).app (A.constant u 0,v)) = _
  rw [Simp.constant_zero]
  exact value e r u v t l s

theorem on_equal {x y : A.obj 0} (z : B.obj 0) (f : Map (times A B) C)
    (p : A.cls x = A.cls y) : C.cls (f.app (x,z)) = C.cls (f.app (y,z)) := by
  let i := (joint (identity A) (hold A z)).thenMap f
  have h : C.cls (f.app (x,B.constant z 0)) = C.cls (f.app (y,B.constant z 0)) :=
    congrArg i.components p
  rw [Simp.constant_zero] at h
  exact h

theorem on_equal' {x y : B.obj 0} (z : A.obj 0) (f : Map (times A B) C)
    (p : B.cls x = B.cls y) : C.cls (f.app (z,x)) = C.cls (f.app (z,y)) :=
  on_equal z ((exchange B A).to.thenMap f) p

end Translation
end WeakUnits.Pasting
