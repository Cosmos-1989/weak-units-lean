module
public import WeakUnits.LiftedChains

@[expose] public section

/-! # A covering as a local system of subsets of the total space -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {A B : Thin} {p : Map A B} {x y z : A.Obj} {b c : B.Obj}

namespace Lifts
variable (H : Lifts p)


def atChain (s : Simplex B n) : Links A.Obj n where
  atPair i j a b := ∃ t : Simplex A n, thenMap t p = s ∧ t.app i = a ∧ t.app j = b
  rev := by rintro _ _ _ _ ⟨t,g,h,l⟩; exact ⟨t,g,l,h⟩
  mul := by
    rintro _ j _ _ _ _ ⟨t,g,h,k⟩ ⟨u,v,e,w⟩
    cases H.unique j (g.trans v.symm) (k.trans e.symm)
    exact ⟨_,g,h,w⟩
  diag := by rintro _ _ _ ⟨_,_,h,k⟩; exact h.symm.trans k
  move := by rintro _ _ ⟨t,g,h,_⟩ j; exact ⟨_,t,g,h,rfl⟩

def family : Family B A.Obj where
  val := H.atChain
  nat := by
    intro l n f s
    apply Links.ext
    intro i j x y
    constructor
    · rintro ⟨t,e,h,k⟩
      exact ⟨thenMap f t,congrArg (thenMap f) e,h,k⟩
    rintro ⟨t,e,rfl,rfl⟩
    obtain ⟨u,g,w⟩ := H.lift s (f.app i) (t.app i) (congrArg (fun r => r.app i) e)
    have a : thenMap f u = t := H.unique i ((congrArg (thenMap f) g).trans e.symm) w
    exact ⟨u,g,w,congrArg (fun r => r.app j) a⟩

theorem vertex (x : A.Obj) : H.family.live (p.app x) x :=
  ⟨constant (ordinal 0) x,rfl,rfl,rfl⟩

theorem under (h : H.family.live b x) : p.app x = b := by
  obtain ⟨t,e,g,_⟩ := h
  rw [← g]
  exact congrArg (fun r => r.app (0 : Fin 1)) e

theorem along (h : A.le x y) : H.family.edge (p.mono h) x y := by
  refine ⟨pair h,?_,rfl,rfl⟩
  have k : side (m := 1) 0 1 (by decide) = ident 1 := by
    apply map_eq
    intro i
    change (if (i : Fin 2).val = 0 then (0 : Fin 2) else 1) = i
    split <;> omega
  have e := read_pair (thenMap (pair h) p) 0 1 (by decide)
  rw [k] at e
  exact e
end Lifts
end Covering
end WeakUnits.Join
