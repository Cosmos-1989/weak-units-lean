module
public import WeakUnits.HornTiles

@[expose] public section

/-! # Intersection of a prism simplex with the preceding stages -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

open Theta.Positive.Unital.Prism (duplicate time add_time)
open Skeleta (boundary)
open Track (slab line endAt)
variable {s : Bool} {v : Arrow m n} {t : Arrow m 1}

theorem boundary_iff (v : Arrow m n) :
    (boundary n).has v ↔ ∃ a, a ≤ n ∧ misses v a :=
  ⟨Skeleta.misses,fun ⟨a,w,h⟩ ⟨p,r⟩ => h _ (p.bound a w)
    (congrArg (fun z : Arrow n n => z.atV a w) r)⟩

theorem meets (h : j ≤ n) (s : Bool) (u : Arrow m (n+1)) :
    (stage n s (offset (!s) j)).has ((tile n j).app u) ↔
      (horn (n+1) (offset s j)).has u := by
  constructor
  · rintro (a|e)
    · obtain ⟨v,w,l⟩ := (boundary_iff _).mp a
      let c := if v < j then v else if j < v then v+1 else offset (!s) j
      refine ⟨c,?_,?_,?_⟩
      · cases s <;> simp only [c,offset,Bool.not_false,Bool.not_true,ite_true,ite_false,
          Bool.false_eq_true] <;> split <;> (try split) <;> omega
      · cases s <;> simp only [c,offset,Bool.not_false,Bool.not_true,ite_true,ite_false,
          Bool.false_eq_true] <;> split <;> (try split) <;> omega
      intro i hi
      have m := l i hi
      change (duplicate n j).atV _ (u.bound i hi) ≠ v at m
      cases s <;> simp only [c,duplicate,offset,Bool.not_false,Bool.not_true,ite_true,ite_false,
          Bool.false_eq_true] at m ⊢ <;> split at m <;> split <;> (try split) <;> omega
    refine ⟨offset (!s) j,?_,?_,?_⟩
    · cases s <;> simp [offset] <;> omega
    · cases s <;> simp [offset]
    intro i hi
    have v := e i hi
    cases s <;> simp only [tile,Arrow.comp,test,time,duplicate,offset,Bool.not_false,Bool.not_true,
      ite_true,ite_false,Bool.false_eq_true] at v ⊢ <;> split at v <;> omega
  rintro ⟨v,w,k,l⟩
  by_cases z : v = offset (!s) j
  · subst v
    refine .inr (fun a g => ?_)
    have p := l a g
    cases s <;> simp only [tile,Arrow.comp,test,time,duplicate,offset,Bool.not_false,Bool.not_true,
      ite_true,ite_false,Bool.false_eq_true] at p ⊢ <;> split <;> (try split) <;> omega
  refine .inl ((boundary_iff _).mpr ⟨if v < j then v else v-1,?_,?_⟩)
  · split <;> omega
  intro a ha
  have p := l a ha
  change (duplicate n j).atV _ (u.bound a ha) ≠ _
  cases s <;> simp only [duplicate,offset,Bool.not_false,Bool.not_true,ite_true,ite_false,
    Bool.false_eq_true] at k z ⊢ <;> split <;> (try split) <;> omega

end Horn
end WeakUnits.Pasting
