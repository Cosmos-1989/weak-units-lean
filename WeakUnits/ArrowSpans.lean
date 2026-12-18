module
public import WeakUnits.ArrowOutputs

@[expose] public section

/-! # A composable pair of families determines a map to the two-column spine -/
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

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

abbrev spineAt (A : Boundary (restrict W.step X) Z) (x : C.Obj) := (A.spans (panel x)).space

theorem spine_ext {r s : (spineAt A x).obj n}
    (e : r.item (0 : Fin 2) = s.item (0 : Fin 2)) (k : r.item (1 : Fin 2) = s.item (1 : Fin 2)) :
    r = s := by
  have w (j : Fin 2) : r.item j = s.item j := by
    have t : j = 0 ∨ j = 1 := by omega
    rcases t with rfl|rfl <;> assumption
  have u (j : Fin 2) := (r.fits j).symm.trans
    ((congrArg (A.endpoint x).app (w j)).trans (s.fits j))
  apply Pasting.Over.Fields.Record.ext _ w
  apply Pasting.Over.Fields.Record.ext (congrArg Boundary.Pair.key (u 0))
  intro i
  change Fin 3 at i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact congrArg Boundary.Pair.left (u 0)
  · exact congrArg Boundary.Pair.right (u 0)
  · exact congrArg Boundary.Pair.right (u 1)

variable (A)

variable (f : Transform P (hom X a b)) (g : Transform P (hom X b c))

def row (x : C.Obj) (t : (P.obj x).obj n) : (spineAt A x).obj n where
  key :=
    { key := (domBase A).app ((ob X).constant b n)
      item := fun i => (ob X).constant (if i.val = 0 then a else if i.val = 1 then b else c) n
      fits := by
        intro i
        change Fin 3 at i
        have same {a b} (f : Transform P (hom X a b)) :
            (domBase A).app ((ob X).constant a n) = (domBase A).app ((ob X).constant b n) :=
          (congrArg (domBase A).app (src_input f t).symm).trans
            (((A.endpoint x).app ((input f x).app t)).atLeft.trans
              (((A.endpoint x).app ((input f x).app t)).atRight.symm.trans
                (congrArg (domBase A).app (dst_input f t))))
        have l : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases l with rfl|rfl|rfl
        · exact same f
        · rfl
        exact (same g).symm }
  item := fun j => if j.val = 0 then (input f x).app t else (input g x).app t
  fits := by
    intro j
    change Fin 2 at j
    have l : j = 0 ∨ j = 1 := by omega
    rcases l with rfl|rfl
    · exact Boundary.Pair.ext (src_input f t) (dst_input f t)
    exact Boundary.Pair.ext (src_input g t) (dst_input g t)

def chain (x) : Map (P.obj x) (spineAt A x) where
  app t := row A f g x t
  natural u t := spine_ext ((input f x).natural u t) ((input g x).natural u t)
end Action
end
end Outer

end Positive
end WeakUnits.Theta
