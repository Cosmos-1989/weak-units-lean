module
public import WeakUnits.AnchorContraction
public import WeakUnits.ChangeCoordinate

@[expose] public section

/-! # Initial and final segments in a fan triangulation -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

namespace Shear
open Pasting.Coordinates (Gives joint)
open Pasting.Arc (fibre)
variable (E : Diagram ord)

def initial (n : Nat) : ord.Hom n (n+1) :=
  ⟨⟨fun i _ => i,fun _ h => Nat.le_succ_of_le h,fun _ _ _ _ h => h⟩,fun _ _ _ _ h => h⟩

def last (n : Nat) : ord.Hom (1 : Nat) (n+1) :=
  ⟨⟨fun i _ => n+i,fun _ h => Nat.add_le_add_left h n,
    fun _ _ _ _ h => Nat.add_le_add_left h n⟩,fun _ _ _ _ h => Nat.add_lt_add_left h n⟩

def first (n : Nat) : ord.Hom (1 : Nat) (n+1) := ray (0 : Vtx n)
def long (n : Nat) : ord.Hom (1 : Nat) (n+1) := ray (Fin.last n)

theorem double {f g : ord.Hom (1 : Nat) n}
    (a : f.val.first = g.val.first) (b : f.val.last = g.val.last) : f = g := by
  apply Subtype.ext
  apply Arrow.ext
  intro j h
  change j ≤ 1 at h
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact a
  exact b

theorem zero : first 0 = ord.one (1 : Nat) := double rfl rfl

theorem final_first (n : Nat) :
    ord.mul (first 1) (add.map (last n)) = ord.mul (long n) (initial (n+1)) := double rfl rfl

theorem final_last (n : Nat) :
    ord.mul (up.val (1 : Nat)) (add.map (last n)) = last (n+1) := double rfl (by
  change n + 1 + 1 = n + 1 + 1
  rfl)

theorem final_long (n : Nat) :
    ord.mul (long 1) (add.map (last n)) = long (n+1) := double rfl rfl

theorem initial_first (v : Vtx n) :
    ord.mul (first 1) (add.map (ray v)) = first (n+1) := double rfl rfl

theorem initial_last (v : Vtx n) :
    ord.mul (up.val (1 : Nat)) (add.map (ray v)) = ord.mul (ray v) (up.val (n+1)) := rfl

theorem initial_long (v : Vtx n) :
    ord.mul (long 1) (add.map (ray v)) = ray v.succ := double rfl rfl

theorem initial_ray (v : Vtx n) :
    ord.mul (ray v) (initial (n+1)) = ray v.castSucc := double rfl rfl

theorem square {a b c d : Nat} {p : ord.Hom a b} {q : ord.Hom b d}
    {r : ord.Hom a c} {s : ord.Hom c d} (h : ord.mul p q = ord.mul r s) (t : (E.obj d).obj n) :
    (E.res p).app ((E.res q).app t) = (E.res r).app ((E.res s).app t) :=
  (E.comp _ _ t).trans ((congrArg (fun u => (E.res u).app t) h).trans (E.comp r s t).symm)

end Shear
end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
