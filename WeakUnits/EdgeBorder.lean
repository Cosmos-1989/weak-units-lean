module
public import WeakUnits.EdgeCompression

@[expose] public section

/-! # Extending a prescribed pair of endpoints to an edge -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Arc
variable {p : Map X Y} {a b c : X.obj 0} {u v : X.obj 1} {i : Fin 2}

open Track

theorem inc : Below ends (full _) := fun _ _ => trivial

def border (e : Fin 2 → X.obj 0) : PartialMap ends X where
  val t _ := X.constant (if Arrow.first t = 0 then e 0 else e 1) _
  natural := by
    rintro m n u t (rfl|rfl)
    · exact (X.constant_natural (e 0) u).symm
    exact (X.constant_natural (e 1) u).symm

theorem over (p : Map X Y) (e : Fin 2 → X.obj 0) (w : Y.obj 1)
    (h : ∀ j, p.app (e j) = atEnd w j) : (border e).post p = (across w).restr inc := by
  apply PartialMap.ext
  rintro n t (rfl|rfl)
  · exact (p.natural (Arrow.drop n) (e 0)).trans
      ((congrArg (fun z => Y.constant z n) (h 0)).trans (pull_end _ _ _))
  exact (p.natural (Arrow.drop n) (e 1)).trans
    ((congrArg (fun z => Y.constant z n) (h 1)).trans (pull_end _ _ _))

def read (t : PartialMap (full (simplex 1)) X) := t.val (Arrow.ident 1) trivial

theorem read_end {t : PartialMap (full (simplex 1)) X} {e : Fin 2 → X.obj 0}
    (h : t.restr inc = border e) (j) : atEnd (read t) j = e j := by
  have l : j = 0 ∨ j = 1 := by omega
  rcases l with rfl|rfl
  · exact (t.natural (const 0 0) (Arrow.ident 1) trivial).symm.trans
      ((val_eq h _ (.inl rfl)).trans (X.constant_zero _))
  exact (t.natural (const 1 0) (Arrow.ident 1) trivial).symm.trans
    ((val_eq h _ (.inr rfl)).trans (X.constant_zero _))

theorem read_over {t : PartialMap (full (simplex 1)) X} {w : Y.obj 1} (h : t.post p = across w) :
    p.app (read t) = w := (val_eq h (Arrow.ident 1) trivial).trans (Y.ident w)

theorem lift_ends (k : TrivialFibration p) (e : Fin 2 → X.obj 0) (w : Y.obj 1)
    (h : ∀ j, p.app (e j) = atEnd w j) :
    ∃ v, (∀ j, atEnd v j = e j) ∧ p.app v = w := by
  obtain ⟨t,l,r⟩ := k inc _ _ (over p e w h)
  exact ⟨read t,read_end l,read_over r⟩
end Arc
end WeakUnits.Pasting
