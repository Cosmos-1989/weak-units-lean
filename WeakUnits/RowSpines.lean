module
public import WeakUnits.ProductFamily
public import WeakUnits.InnerReduction

@[expose] public section

/-! # Row restriction and its natural map to families of composable arrows -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

noncomputable section
open Boundary (Good under closed)
open Outer (Total CompleteSegal)
open Pasting.Over.Fields (Record)
variable {X T : Pre (wreath C)} {S : Support C} {Z : Simp}
    {A : Boundary (restrict W.step T) Z}

def blocks (C : Cat) (i : Nat) : Fun C (wreath C) where
  obj := block i
  map f := expandMap f i
  ident := block_unit i
  comp f h := block_mul (Arrow.ident i) (Arrow.ident i) f h

abbrev slice (T : Pre (wreath C)) (i : Nat) := T.pull (blocks C i)

theorem column_square (f : C.hom x y) (j : Fin m) :
    mul (column (block m x) j) (expandMap f m) =
      mul (up f) (column (block m y) j) :=
  (repeat_column f j).trans (up_column (X := block m y) j f).symm

theorem here (f : C.hom x y) (j : Fin (m+1)) :
    mul (vertex (block m x) j.val (Nat.le_of_lt_succ j.isLt)) (expandMap f m) =
      vertex (block m y) j.val (Nat.le_of_lt_succ j.isLt) := point_one rfl

variable (d : Good A S.wreathSystem) (i : Nat)

abbrev targetFamily := Boundary.Bundle.obj (A.adjacent i) (T := fun _ => under T) (fun _ => d.next)

def project : Transform (slice T i) (targetFamily d i) where
  val x := (A.spine (block i x)).map
  natural := by
    intro x y n f t
    apply Record.ext
    · apply Record.ext (d.allMaps (expandMap f i) _)
      intro j
      exact (T.comp _ (expandMap f i) t).trans (congrArg (fun h => (T.act h).app t) (here f j))
    intro j
    exact (T.comp (column (block i x) j) (expandMap f i) t).trans
      ((congrArg (fun h => (T.act h).app t) (column_square f j)).trans
        (T.comp (up f) _ t).symm)

theorem project_trivial (x : C.Obj) : TrivialFibration ((project d i).val x) :=
  d.spinal (block i x)

include d in
theorem key_kan (k : KanObject Z) : KanObject (A.key i).space :=
  KanFibration.domain (p := (A.key i).proj)
    (Pasting.Over.Fields.kan _ (fun _ => d.kan _)) k
end

end Row
end Positive
end WeakUnits.Theta
