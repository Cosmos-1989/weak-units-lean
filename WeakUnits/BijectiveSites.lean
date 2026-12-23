module
public import WeakUnits.IndexInverse

@[expose] public section

/-! # Constructing the strict inverse and transferring fibrancy along a bijective index -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}


namespace Index
variable {D : Cat} {V : Wide D} {x y z : C.Obj}

namespace Bijective
variable {F : Index W V} (w : Bijective F)

def back (x) := (w.onto x).choose
theorem right (x) : F.obj (w.back x) = x := (w.onto x).choose_spec
theorem left (x) : w.back (F.obj x) = x := w.injective (w.right _)

def pre {a b : D.Obj} (g : D.hom a b) :=
  (w.full (carry (w.right a) (w.right b) g)).choose

theorem spec {a b : D.Obj} (g : D.hom a b) :
    F.map (w.pre g) = carry (w.right a) (w.right b) g :=
  (w.full _).choose_spec

def inverse : Index V W where
  obj := w.back
  map := w.pre
  ident a := by
    apply w.faithful
    rw [w.spec,carry_unit,F.ident]
  comp f g := by
    apply w.faithful
    rw [w.spec,F.comp,w.spec,w.spec,carry_mul]
  keep := by
    intro a b g h
    apply w.reflect
    rw [w.spec]
    exact carry_keeps _ _ h

theorem post : w.inverse.seq F = identity V :=
  Index.ext w.right (fun g => (heq_of_eq (w.spec g)).trans (carry_eq _ _ _))

theorem prior : F.seq w.inverse = identity W :=
  Index.ext w.left (fun {x y} f => reflect_eq w (w.left x) (w.left y)
    ((heq_of_eq (w.spec (F.map f))).trans (carry_eq _ _ _)))

include w in
theorem fibrant {P : Space V} (h : Fibrant P) : Fibrant (P.pull F) :=
  along_inverse F w.inverse w.prior w.post h

end Bijective

end Index
end
end WeakUnits.Theta.Positive
