module
public import WeakUnits.GlobeEvaluation

@[expose] public section

/-! # Single-column evaluation and the universal globular cell -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

namespace Reading
variable (R : Reading D x F) {A B : Enriched V}

def slot (s : D.tests.Column A x) : Slot F A := ⟨s.src,s.dst,R.read s.val⟩

def label (s : Slot F A) : D.tests.Column A x := ⟨s.src,s.dst,R.name s.term⟩

theorem slot_label (s : Slot F A) : R.slot (R.label s) = s :=
  congrArg (Slot.mk s.src s.dst) (R.read_name s.term)

theorem label_slot (s : D.tests.Column A x) : R.label (R.slot s) = s :=
  congrArg (Arrow.mk s.src s.dst) (R.name_read s.val)

theorem slot_map (f : Functor A B) (s : D.tests.Column A x) :
    R.slot ((D.tests.send f).hom.app s) = (inside F).map f (R.slot s) :=
  congrArg (Slot.mk _ _) (R.post s.val (f.hom _ _))

def suspended : Reading (D.tests.step D.dense) (susp x) (inside F) where
  unpack A p := R.slot (arrowAt (D.tests.columns A) p)
  pack A t := arrowPanel (D.tests.columns A) (R.label t)
  left t := R.slot_label t
  right _ := arrow_one _ (R.label_slot _)
  natural f s := R.slot_map f (arrowAt _ s)

theorem suspended_source (p : (D.tests.columns A).Panel (susp x)) :
    (point D).unpack A ((D.tests.columns A).nerve.res (source x) p) =
      (R.suspended.unpack A p).src := at_src _ p

theorem suspended_target (p : (D.tests.columns A).Panel (susp x)) :
    (point D).unpack A ((D.tests.columns A).nerve.res (target x) p) =
      (R.suspended.unpack A p).dst := at_dst _ p

end Reading

def globular : (n k : Nat) → Reading (description n) (disk n k) (cells n k)
  | 0, k => Reading.zero k
  | n+1, 0 => Reading.point (description n)
  | n+1, k+1 => (globular n k).suspended

abbrev globe (n k : Nat) := (description n).shape (disk n k)

def generator (n k : Nat) : (cells n k).obj (globe n k) :=
  (globular n k).read ((strict n).one (globe n k))

theorem generate {A : (strict n).Obj} (f : (strict n).Hom (globe n k) A) :
    (cells n k).map f (generator n k) = (globular n k).read f :=
  ((globular n k).post _ f).symm.trans (congrArg (globular n k).read ((strict n).left f))

theorem free_globe {A : (strict n).Obj} (s : (cells n k).obj A) :
    ∃ f : (strict n).Hom (globe n k) A, (cells n k).map f (generator n k) = s ∧
      ∀ g : (strict n).Hom (globe n k) A, (cells n k).map g (generator n k) = s → g = f :=
  ⟨(globular n k).name s,(generate _).trans ((globular n k).read_name _),fun g e =>
    (globular n k).inj ((generate g).symm.trans (e.trans ((globular n k).read_name s).symm))⟩

end
end WeakUnits.StrictTower.Globes
