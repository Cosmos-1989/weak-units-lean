module
public import WeakUnits.ReflectTriangles

@[expose] public section

/-! # Two binary diagrams and two relative edges suffice for an inverse -/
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

namespace Transport
variable {Y : Pre (wreath C)} {R : Simp} {B : Boundary (restrict W.step Y) R}
    (p : Transform X Y)
    {f g : (arr X).obj 0}

open SmallObject
open Entire.Generated (Hit Request)

abbrev Four (X : Pre C) := Bool × Bool → Request X

def data (t u : (tri X).obj 0) (a b : (arr X).obj 1) : Four X
  | (false,false) => ⟨_,0,t⟩
  | (false,true) => ⟨_,0,u⟩
  | (true,false) => ⟨_,1,a⟩
  | (true,true) => ⟨_,1,b⟩

theorem finite (h : Invertible A f) (k : KanFibration (edgeBase A)) :
    ∃ D : Four X, ∀ {Y : Pre (wreath C)} {R : Simp}
      (B : Boundary (restrict W.step Y) R) (p : Transform Y X), Mono p →
      (∀ i, Hit p (D i)) → ∃ y, Invertible B y ∧ (arrows p).app y = f := by
  obtain ⟨g,l⟩ := h
  obtain ⟨t,a,v⟩ := evidence l.left k
  obtain ⟨u,b,w⟩ := evidence l.right k
  refine ⟨data t u a b,?_⟩
  intro Y R B p m z
  obtain ⟨t',ht⟩ := z (false,false)
  obtain ⟨u',hu⟩ := z (false,true)
  obtain ⟨a',ha⟩ := z (true,false)
  obtain ⟨b',hb⟩ := z (true,true)
  change (p.val _).app t' = t at ht
  change (p.val _).app u' = u at hu
  change (arrows p).app a' = a at ha
  change (arrows p).app b' = b at hb
  let f' := (legMap Y .fst).app t'
  let g' := (legMap Y .snd).app t'
  have r : (arrows p).app f' = f :=
    (p.natural _ _).trans ((congrArg (legMap X .fst).app ht).trans v.fst)
  have s : (arrows p).app g' = g :=
    (p.natural _ _).trans ((congrArg (legMap X .snd).app ht).trans v.snd)
  refine ⟨f',⟨g',reflect_ends p m ?_,reflect_ends p m ?_,
    reflect_cancels p m (B := A) (t := t') (u := a') ?_,
    reflect_cancels p m (B := A) (t := u') (u := b') ?_⟩,r⟩
  · erw [r,s]; exact l.forward
  · erw [r,s]; exact l.backward
  · erw [r,s,ht,ha]; exact v
  erw [s,r,hu,hb]; exact w
end Transport
end
end Outer

end Positive
end WeakUnits.Theta
