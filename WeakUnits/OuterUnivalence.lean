module
public import WeakUnits.EquivalenceComponents

@[expose] public section

/-! # Equivalence between objects is precisely connectedness over the prescribed boundary -/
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

variable {f g h j r s : (arr X).obj 0} {a b c : (ob X).obj 0}

theorem from_path (k : Binary A) (v : KanFibration (domBase A)) (l : KanFibration (edgeBase A))
    (p : Linked A a b) :
    ∃ f, (dom X).app f = a ∧ (cod X).app f = b ∧ Invertible A f := by
  obtain ⟨u,s,t,q⟩ := p.compress v
  have e : (domBase A).app u = Z.constant ((domBase A).app a) 1 :=
    (q.atEnd 0).trans (congrArg (fun y => Z.constant ((domBase A).app y) 1) s)
  let w : A.Pair 1 := ⟨_,(ob X).constant a 1,u,(domBase A).natural (Arrow.drop 1) a,e⟩
  have h : (edgeBase A).app ((one X).app a) = atEnd w 0 :=
    Boundary.Pair.ext ((dom_one _).trans (Pasting.Arc.constant a 0).symm)
      ((cod_one _).trans s.symm)
  obtain ⟨y,m,z⟩ := Pasting.Arc.lift l w 0 _ h
  have d : (edgeBase A).app (atEnd y 1) = atEnd w 1 :=
    (Pasting.Arc.natural _ y 1).trans (congrArg (fun t => atEnd t 1) z)
  have i : Invertible A (atEnd y 0) := m.symm ▸ invertible_one A a
  exact ⟨atEnd y 1,(congrArg Boundary.Pair.left d).trans (Pasting.Arc.constant a 1),
    (congrArg Boundary.Pair.right d).trans t,Invertible.transport k l y 0 1 i⟩

theorem Complete.criterion (d : Complete A) (k : Binary A)
    (v : KanFibration (domBase A)) (l : KanFibration (edgeBase A)) :
    Linked A a b ↔ ∃ f, (dom X).app f = a ∧ (cod X).app f = b ∧ Invertible A f := by
  refine ⟨from_path k v l,?_⟩
  rintro ⟨f,rfl,rfl,e⟩
  exact d.linked v e

structure Regular (A : Boundary (restrict W.step X) Z) : Prop where
  binary : Binary A
  objects : KanFibration (domBase A)
  arrows : KanFibration (edgeBase A)
  complete : Complete A

theorem Regular.criterion (k : Regular A) :
    Linked A a b ↔ ∃ f, (dom X).app f = a ∧ (cod X).app f = b ∧ Invertible A f :=
  k.complete.criterion k.binary k.objects k.arrows

theorem Regular.equivalences (k : Regular A) (f : (arr X).obj 0) :
    Invertible A f ↔ (one X).saturation.has f :=
  ⟨k.complete.contains f,Invertible.of_saturated k.binary k.arrows⟩

end
end Outer

end Positive
end WeakUnits.Theta
