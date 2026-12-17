module
public import WeakUnits.SuspendedLifting

@[expose] public section

/-! # Reading simplicial maps into the relative spine as strips of partial maps -/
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

open Pasting.Over.Fields

variable (b : PartialMap V₁ (A.spans R).space)

def stripParam : Strip (power X V₁) R where
  obj j h :=
    ⟨fun t k => (b.val t k).key.item ⟨j,Nat.lt_succ_of_le h⟩,
      fun u t k => congrArg (fun z => Record.item (Record.key z) ⟨j,Nat.lt_succ_of_le h⟩)
        (b.natural u t k)⟩
  col j := ⟨fun t k => (b.val t k).item j,
    fun u t k => congrArg (fun z => Record.item z j) (b.natural u t k)⟩
  left j := PartialMap.ext fun t k => congrArg Pair.left ((b.val t k).fits j)
  right j := PartialMap.ext fun t k => congrArg Pair.right ((b.val t k).fits j)

theorem strip_obj (j hj) :
    ((stripParam b).obj j hj).post (A.proj (pt C)) = b.post (A.spans R).proj :=
  PartialMap.ext fun t k => (b.val t k).key.fits _

theorem strip_eq (t : PartialMap V₁ (X.obj R))
    (h : Strip.read (power X V₁) t = stripParam b) (v : t.post (A.proj R) = b.post (A.spans R).proj) :
    t.post (A.spine R).map = b :=
  PartialMap.ext fun x k => Record.ext
    (Record.ext (Pasting.val_eq v x k) fun j => Pasting.val_eq
      (congrArg (fun s => Strip.obj s j.val (Nat.le_of_lt_succ j.isLt)) h) x k)
    fun j => Pasting.val_eq (congrArg (fun s => Strip.col s j) h) x k

variable {a : PartialMap U (X.obj R)} (e : a.post (A.spine R).map = b.restr i)

include e in
theorem strip_obj_restr (j hj) :
    ((stripParam b).obj j hj).restr i = a.post (X.act (vertex R j hj)) :=
  PartialMap.ext fun t k => congrArg
    (fun z => Record.item (Record.key z) ⟨j,Nat.lt_succ_of_le hj⟩) (Pasting.val_eq e t k).symm

include e in
theorem strip_col_restr (j) :
    ((stripParam b).col j).restr i = a.post (X.act (column R j)) :=
  PartialMap.ext fun t k => congrArg (fun z => Record.item z j) (Pasting.val_eq e t k).symm

end
end Boundary
end Positive
end WeakUnits.Theta
