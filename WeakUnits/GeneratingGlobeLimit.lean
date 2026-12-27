module
public import WeakUnits.JointSpineLifts
public import WeakUnits.FieldsLifting

@[expose] public section

/-! # The diagram of generating globes, evaluated by successive fibre products -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}

open Pasting.Over.Fields
open Boundary (SpaceEdge)

/-- A parameterized space of compatible assignments together with
restriction from the shape. -/
structure Reading (U : Over Z) where
  cells : Over Z
  read : Over.Hom U cells

def point (U : Over Z) : Reading U := ⟨U,Over.ident U⟩

def assemble (A : Boundary E Z) (S : Shape C)
    (B : ∀ j, Reading (A.suspended.level (S.slot j))) : Reading (A.level S) where
  cells := (product (A.adjacent S.len) (fun j => (B j).cells)).total (A.key S.len).proj
  read := (A.spine S).seq ((map (A.adjacent S.len) (fun j => (B j).read)).total
    (A.key S.len).proj)

/-- A cell of a pasting is specified by a vertex at each joint and
the cells in each column, with the two boundaries of each column
equal to the adjacent vertices. This traverses only generating
globes, including when a vertex has no incident edges. -/
def limit : ∀ (d : Nat) {P : Space (site d)} {Z : Simp} (A : Boundary P Z)
    (S : (theta d).Obj), Reading (A.level S)
  | 0, _, _, A, S => point (A.level S)
  | d+1, _, _, A, S => assemble A S (fun j => limit d A.suspended (S.slot j))

theorem assemble_trivial {S : Shape C} (B : ∀ j, Reading (A.suspended.level (S.slot j)))
    (h : A.Spinal S) (w : ∀ j, TrivialFibration (B j).read.map) :
    TrivialFibration (assemble A S B).read.map :=
  fun i => TrivialFibration.seq h (trivial (A.adjacent S.len) (f := fun j => (B j).read) w) i

theorem spine_trivial {S : Shape C} (B : ∀ j, Reading (A.suspended.level (S.slot j)))
    (k : KanFibration (A.spine S).map) (w : ∀ j, TrivialFibration (B j).read.map)
    (h : HEquiv (assemble A S B).read.map) : A.Spinal S :=
  KanFibration.of_equivalence k (HEquiv.cancel_right (HEquiv.of_trivial
    (trivial (A.adjacent S.len) (f := fun j => (B j).read) w)) h)

end Globes
end
end WeakUnits.Theta.Positive
