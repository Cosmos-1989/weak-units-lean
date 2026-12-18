module
public import WeakUnits.SpineEquivalence

@[expose] public section

/-! # The fixed endpoint pair at each column of an arbitrary partial chart -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (StringDiagram SimpIso KanFibration KanObject TrivialFibration HEquiv Sub)
open Pasting.Over.Fields (Record)
variable {X Y : Pre (wreath C)} {R : Shape C} {U V₁ : Sub K} {i : Pasting.Below U V₁}
    {A : Boundary (restrict W.step X) Z} {S : Support C} {J : Columns R}

namespace Core
variable (p : Chart (power X V₁) J) (b : PartialMap V₁ Z)
    (h : ∀ j hj, (p.obj j hj).post (A.proj (pt C)) = b)
    (a : PartialMap U (X.obj R))
    (v : ∀ j hj, (p.obj j hj).restr i = a.post (X.act (vertex R j hj)))

def pairs (h : ∀ j hj, (p.obj j hj).post (A.proj (pt C)) = b) (j : Fin R.len) :
    PartialMap V₁ A.ends where
  val t k := ⟨b.val t k,_,_,Pasting.val_eq (h j.val (Nat.le_of_lt j.isLt)) t k,
    Pasting.val_eq (h _ j.isLt) t k⟩
  natural u t k := Pair.ext ((p.obj _ _).natural u t k) ((p.obj _ _).natural u t k)

include v in
theorem pairs_restr (j : Fin R.len) :
    (a.post (X.act (column R j))).post (A.endpoint _) = (pairs p b h j).restr i := by
  apply PartialMap.ext
  intro n t w
  refine Pair.ext ?_ ?_
  · exact (Pasting.val_eq ((Strip.read (power X U) a).left j) t w).trans
      (Pasting.val_eq (v _ _) t w).symm
  exact (Pasting.val_eq ((Strip.read (power X U) a).right j) t w).trans
      (Pasting.val_eq (v _ _) t w).symm

theorem pairs_over (j : Fin R.len) (f : C.hom x (R.slot j)) (l) :
    ((p.col j).val f l).post (A.endpoint x) = pairs p b h j :=
  PartialMap.ext fun t k => Pair.ext (Pasting.val_eq (p.left j f l) t k)
    (Pasting.val_eq (p.right j f l) t k)

variable (q : ∀ j, PartialMap V₁ (X.obj (susp (R.slot j))))
    (e : ∀ j, (q j).post (A.endpoint _) = pairs p b h j)

def assembled (e : ∀ j, (q j).post (A.endpoint _) = pairs p b h j) :
    PartialMap V₁ (A.spans R).space where
  val x t :=
    ⟨⟨b.val x t,fun j => (p.obj j.val (Nat.le_of_lt_succ j.isLt)).val x t,
        fun _ => Pasting.val_eq (h _ _) x t⟩,
      fun j => (q j).val x t,fun j => Pasting.val_eq (e j) x t⟩
  natural u x t := Record.ext (Record.ext (b.natural u x t) fun _ => (p.obj _ _).natural u x t)
    (fun j => (q j).natural u x t)

include v in
theorem agrees (r : ∀ j, (q j).restr i = a.post (X.act (column R j)))
    (g : a.post (A.proj R) = b.restr i) :
    a.post (A.spine R).map = (assembled p b h q e).restr i :=
  PartialMap.ext fun x t => Record.ext (Record.ext (Pasting.val_eq g x t)
    fun _ => (Pasting.val_eq (v _ _) x t).symm) (fun j => (Pasting.val_eq (r j) x t).symm)

end Core
end
end Boundary
end Positive
end WeakUnits.Theta
