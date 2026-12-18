module
public import WeakUnits.DiagonalKan

@[expose] public section

/-! # Moving an entire lifting square along a path on the base -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Lifting
open Track
variable {p : Map X Y} {q : Map Y Z} {i : Below U V}

theorem follow (k : KanFibration p) (j : Fin 2)
    (a : PartialMap U X) (b : PartialMap (line U) Y) (e : a.post p = along b j) :
    ∃ r : PartialMap (line U) X, along r j = a ∧ r.post p = b := by
  let g : Below (empty K) U := fun _ w => False.elim w
  let s : PartialMap (line (empty K)) X := ⟨fun _ v => False.elim v,fun _ _ v => False.elim v⟩
  obtain ⟨r,_,l,t⟩ := lift k g j s a b (PartialMap.ext fun _ v => False.elim v)
    (PartialMap.ext fun _ v => False.elim v) e
  exact ⟨r,l,t⟩

def Square (p : Map X Y) (i : Below U V) (b : PartialMap V Y) :=
  ∀ a : PartialMap U X, a.post p = b.restr i →
    ∃ s : PartialMap V X, s.restr i = a ∧ s.post p = b

theorem move (k : KanFibration p) (j l : Fin 2) (b : PartialMap (line V) Y)
    (w : Square p i (along b l)) : Square p i (along b j) := by
  intro a e
  obtain ⟨s,x,r⟩ := follow k j a (b.restr (mono i)) e
  obtain ⟨t,h,u⟩ := w (along s l) (congrArg (fun v => along v l) r)
  obtain ⟨q,v,_,eq⟩ := lift k i l s t b h.symm r u
  exact ⟨along q j,(congrArg (fun w => along w j) v).trans x,congrArg (fun w => along w j) eq⟩

theorem slide (k : KanFibration p) (l : KanFibration q) {b : PartialMap V Y}
    (r : PartialMap (line V) Z) (h : b.post q = along r 1)
    (w : ∀ c : PartialMap V Y, c.post q = along r 0 → Square p i c) :
    Square p i b := by
  obtain ⟨d,rfl,s⟩ := follow l 1 b r h
  exact move k 1 0 d (w _ (congrArg (fun v => along v 0) s))

end Lifting
end WeakUnits.Pasting
