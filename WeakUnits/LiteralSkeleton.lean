module
public import WeakUnits.TaggedTopCells
public import WeakUnits.CoordinateExtension
public import WeakUnits.StrictNerve

@[expose] public section

/-! # A strict nerve whose restriction equals the given lower nerve -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
open Collapse
variable {n : Nat} {N M L : SetPre (theta n)} {T U V : Pre (theta (n+1))}
   (a : Transform N.const (T.pull (Reduction.top n).i))

theorem retract (n : Nat) (x : (theta n).Obj) :
    (Reduction.top n).r.obj ((Reduction.top n).i.obj x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    change Shape (theta n) at x
    obtain ⟨m,t⟩ := x
    exact congrArg (Shape.mk m) (funext fun i => ih (t i))

theorem embedding (n : Nat) : Function.Injective (Reduction.top n).i.obj :=
  fun x y h => (retract n x).symm.trans
    ((congrArg (Reduction.top n).r.obj h).trans (retract n y))

theorem fresh (n : Nat) (x : (theta n).Obj) :
    (Reduction.top n).i.obj x ≠ (topGlobe (n+1)).obj :=
  fun e => (tall_iff _ _).mp (top_tall (n+1)) (e ▸ Reduction.low_obj n x)

def table : Table (assigned a).pi :=
  extend _ (assignedLower a) _ (cells a)

def nerve := rename (table a)

theorem restriction : (nerve a).pull (Reduction.top n).i = N :=
  exact_below _ (assignedLower a) _ _ (embedding n)

theorem below (x : (theta n).Obj) :
    table a ((Reduction.top n).i.obj x) = ofIso (assignedLower a) x :=
  oldEntry _ _ _ _ (embedding n) x

theorem above : table a (topGlobe (n+1)).obj = cells a := newEntry _ _ _ _ (fresh n)

theorem topCells : (nerve a).obj (topGlobe (n+1)).obj = Cells a :=
  congrArg Entry.carrier (above a)

end
end WeakUnits.Theta.Literal
