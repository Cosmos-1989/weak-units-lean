module
public import WeakUnits.RowValidity

@[expose] public section

/-! # Recognition from marked presentations of the horizontal rows -/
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

open Disks (globes)
open Boundary (Marked column_mem)
variable {D X T : Pre (theta (n+1))} {P : Space (site (n+1))}
    {A : Marking (globes (n+1)) P}
    {Y : Pre (theta n)} {Q : Space (site n)}
    {B : Marking (globes n) Q} {i j : Nat}

open Realization (Presents Local)
variable (A : Marking (globes (n+1)) P) (p : Mor P (restrict (site (n+1)) D))

/-- A presentation in one lower dimension, with weakly equivalent source and
target diagrams. Only marked columns have to be checked on the source. -/
structure Decomposition (j : Nat) where
  src : Space (site n)
  dst : Pre (theta n)
  marks : Marking (globes n) src
  map : Mor src (restrict (site n) dst)
  left : Mor src (horizontal P j)
  right : Transform (slice D j) dst
  square : left.seq ((pieceLabel p j).seq (arrow (site n) right)) = map
  weak : left.Weak
  equiv : ∀ x, HEquiv (right.val x)
  columns : Columns A marks left
  valid : (marks.valid dst).has map.plain
  universal : Presents marks map valid

theorem inner (d : ∀ j, Decomposition A p j) (k : CompleteSegal T) :
    InnerEquivalences p T ∧ InnerTests A p T := by
  constructor
  · intro i j
    let z := d j
    exact narrow (p := pieceLabel p j) z.right z.left (toModel k i) z.square z.equiv z.weak
      (equivalent k i) (fun _ => object_kan k.fibrant.injective _) (complete k i)
      (probe_equiv z.universal (complete k i))
  intro r e i
  rw [diagram]
  let z := d i
  exact hits (p := pieceLabel p i) z.right z.left (toModel k i) z.square z.equiv z.weak
    (equivalent k i) (fun _ => object_kan k.fibrant.injective _) (complete k i)
    ((onRow i P T).app r)
    (probe_hits z.universal (complete k i) _ (column_test z.columns k r e))

theorem from_rows (z : Transform D X) (h : (A.valid X).has (label p z).plain)
    (u : CoversUnits A p) (l : Local z) (d : ∀ j, Decomposition A p j) :
    Presents A (label p z) h := recognition A p z h u l (fun _ => inner A p d)
end

end Row
end Positive
end WeakUnits.Theta
