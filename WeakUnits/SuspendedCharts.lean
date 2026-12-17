module
public import WeakUnits.LiftCovered

@[expose] public section

/-! # Converting a boundary value and inner sieve into the suspended chart -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap Sub KanFibration)
variable {Z : Simp} {U V₁ : Sub K} {i : Pasting.Below U V₁}

variable {X : Pre (wreath C)} {A : Boundary (restrict W.step X) Z} {S : Support C}
    {R : Shape C} {J : Columns R}

abbrev under (X : Pre (wreath C)) := X.pull (suspension C)

def fstEnd (A : Boundary (restrict W.step X) Z) : Map A.ends (X.obj (pt C)) :=
  ⟨fun p => p.left,fun _ _ => rfl⟩

def sndEnd (A : Boundary (restrict W.step X) Z) : Map A.ends (X.obj (pt C)) :=
  ⟨fun p => p.right,fun _ _ => rfl⟩

def side (A : Boundary (restrict W.step X) Z) (j : Nat) :=
  if j = 0 then fstEnd A else sndEnd A

theorem side_proj (j : Nat) (b : PartialMap V₁ A.ends) :
    (b.post (side A j)).post (A.proj (pt C)) = b.post A.origin := by
  unfold side
  split
  · exact PartialMap.ext fun t k => (b.val t k).atLeft
  exact PartialMap.ext fun t k => (b.val t k).atRight

theorem single_side {b : PartialMap V₁ A.ends} {a : PartialMap U (X.obj (susp x))}
    (e : a.post (A.endpoint x) = b.restr i) (j : Nat) (hj : j ≤ (susp x).len) :
    (b.post (side A j)).restr i = a.post (X.act (vertex (susp x) j hj)) := by
  have m : j ≤ 1 := hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl|rfl
  · exact congrArg (fun z => PartialMap.post z (fstEnd A)) e.symm
  exact congrArg (fun z => PartialMap.post z (sndEnd A)) e.symm

variable {B : Part (yo (C := C) x)} (b : PartialMap V₁ A.ends)
    (p : Label B (power (under X) V₁))
    (h : ∀ {y} (f : C.hom y x) k, (p.val f k).post (A.endpoint y) = b)

def singleChart (h : ∀ {y} (f : C.hom y x) k, (p.val f k).post (A.endpoint y) = b) :
    Chart (power X V₁) (X := susp x) (fun _ => B) where
  obj j _ := b.post (side A j)
  col _ := p
  left := by
    intro y j f k
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun z => PartialMap.post z (fstEnd A)) (h f k)
  right _ f k := by
    have g (d) : side A (d+1) = sndEnd A := rfl
    rw [g]
    exact congrArg (fun z => PartialMap.post z (sndEnd A)) (h f k)

end
end Boundary
end Positive
end WeakUnits.Theta
