module
public import WeakUnits.ClassLabelling

@[expose] public section

/-! # Isomorphisms of parallel cells and path components of the lower fibre -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

open Cells
variable {B : Type} {d directions : Nat} {S : Signature B d directions} {U : Layer S}
  {L : Layer U.next} {i : Fin directions} {hi : i.val = d} {R : Parallel L} {a : B} {x y z : U.X a}

namespace Comparison
variable (M : Comparison A L i hi)

theorem cancel (k : Binary A) (r : M.Detects R) {s : Cells.Hom L x y} {t : Cells.Hom L y x}
    {f g : (arr X).obj 0} (l : Same A (M.label s) f) (w : Same A (M.label t) g) :
    Acts L i hi R (Cells.times L i hi s t) ↔ Cancels A f g := by
  have e : (dom X).app f = M.point x := (same_ends l).1.symm.trans (M.source s)
  rw [M.acts k r x]
  constructor
  · intro u
    obtain ⟨v,b⟩ := k.exists_tri (((same_ends l).2.symm.trans (M.target s)).trans
      ((M.source t).symm.trans (same_ends w).1))
    exact ⟨v,b,(k.compose b (M.triangles s t) l.symm w.symm).trans
      (u.trans (Rel.of_eq (congrArg (one X).app e.symm)))⟩
  rintro ⟨v,b,h⟩
  exact (k.compose (M.triangles s t) b l w).trans
    (h.trans (Rel.of_eq (congrArg (one X).app e)))

theorem inverse (k : Binary A) (r : M.Detects R) {s : Cells.Hom L x y} :
    (∃ t : Cells.Hom L y x, Acts L i hi R (Cells.times L i hi s t) ∧
      Acts L i hi R (Cells.times L i hi t s)) ↔ Invertible A (M.label s) := by
  constructor
  · rintro ⟨t,h,p⟩
    exact ⟨M.label t,(M.target s).trans (M.source t).symm,(M.target t).trans (M.source s).symm,
      (M.cancel k r (s := s) (t := t) (.refl _) (.refl _)).mp h,
      (M.cancel k r (s := t) (t := s) (.refl _) (.refl _)).mp p⟩
  rintro ⟨g,w⟩
  obtain ⟨t,l⟩ := M.onto y x g (w.forward.symm.trans (M.target s)) (w.backward.trans (M.source s))
  exact ⟨t,(M.cancel k r (s := s) (t := t) (.refl _) l).mpr w.left,
    (M.cancel k r (s := t) (t := s) l (.refl _)).mpr w.right⟩

theorem descend (k : Regular A) (r : M.Detects R) (x y : U.X a) :
    Adjacent L i hi R a x y ↔ Linked A (M.point x) (M.point y) := by
  rw [k.criterion]
  constructor
  · rintro ⟨s,e⟩
    exact ⟨_,M.source s,M.target s,(M.inverse k.binary r).mp e⟩
  rintro ⟨f,l,b,h⟩
  obtain ⟨s,t⟩ := M.onto x y f l b
  exact ⟨s,(M.inverse k.binary r).mpr
    ((Invertible.components k.binary k.arrows t.components).mpr h)⟩

theorem marked_iff (k : Regular A) (r : M.Detects R) (s : Cells.Hom L x y) :
    (∃ t : Cells.Hom L y x, Acts L i hi R (Cells.times L i hi s t) ∧
      Acts L i hi R (Cells.times L i hi t s)) ↔ (one X).saturation.has (M.label s) :=
  (M.inverse k.binary r).trans (k.equivalences _)

end Comparison
end
end Outer

end Positive
end WeakUnits.Theta
