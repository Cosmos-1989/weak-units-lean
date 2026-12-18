module
public import WeakUnits.ArrowVertices

@[expose] public section

/-! # A compatible strip of arbitrary length has a realization at every simplicial degree -/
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

variable {R : Shape C}
def asSpine (A : Boundary (restrict W.step X) Z) (p : Strip (X.level n) R) :
    (A.spans R).space.obj n where
  key :=
    { key := (domBase A).app (p.obj 0 (Nat.zero_le _))
      item := fun i => p.obj i.val (Nat.le_of_lt_succ i.isLt)
      fits := by
        intro i
        have same (j : Fin R.len) :
            (domBase A).app (p.obj (j.val+1) j.isLt) =
            (domBase A).app (p.obj j.val (Nat.le_of_lt j.isLt)) :=
          (congrArg (domBase A).app (p.right j).symm).trans
            (((A.endpoint _).app (p.col j)).atRight.trans
              (((A.endpoint _).app (p.col j)).atLeft.symm.trans
                (congrArg (domBase A).app (p.left j))))
        have l (j : Nat) (h : j ≤ R.len) : (domBase A).app (p.obj j h) =
            (domBase A).app (p.obj 0 (Nat.zero_le _)) := by
          induction j with
          | zero => rfl
          | succ j ih => exact (same ⟨j,h⟩).trans (ih (Nat.le_of_lt h))
        exact l _ _ }
  item := p.col
  fits j := Boundary.Pair.ext (p.left j) (p.right j)

theorem assemble (g : A.Good S.wreathSystem) (p : Strip (X.level n) R) :
    ∃ t : (X.obj R).obj n, ∀ j, (X.act (column R j)).app t = p.col j := by
  obtain ⟨q⟩ := Pasting.TrivialFibration.contracts (g.spinal R)
  exact ⟨q.sectionMap.app (asSpine A p),fun j =>
    congrArg (fun z : (A.spans R).space.obj n => z.item j) (q.right (asSpine A p))⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
