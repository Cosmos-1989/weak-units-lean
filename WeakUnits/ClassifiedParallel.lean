module
public import WeakUnits.ClassifiedPure

@[expose] public section

/-! # Parallelism witnessed by one lower pair of faces -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}
open Strings Collapse.Wreath
open Outer (ob)
open Outer.Action (hom atPair)
variable {X Y : Pre (theta n)} {z w : (theta n).Obj}

/-- At height zero no compatibility is required. At a positive height
    it suffices to compare the previous source and target. -/
inductive Parallel (X : Pre (theta n)) : {z : (theta n).Obj} → (Bool → (X.obj z).obj 0) → Prop where
  | point (e : Bool → (X.obj (theta n).pt).obj 0) : Parallel X e
  | faces {z w : (theta n).Obj} (r : GlobeFaces (Support.thetaSystem n) z w)
      {e : Bool → (X.obj w).obj 0}
      (eq : ∀ i, (X.act (r.face i)).app (e false) = (X.act (r.face i)).app (e true)) :
      Parallel X e

theorem Parallel.agrees {e : Bool → (X.obj z).obj 0} (p : Parallel X e) :
    Agrees (Support.thetaSystem n) X e := by
  intro t f k
  cases p with
  | point => exact (k (Disks.terminal n f)).elim
  | faces r h =>
    obtain ⟨i,g,rfl⟩ := r.cover f k
    exact (X.comp g (r.face i) _).symm.trans ((congrArg (X.act g).app (h i)).trans (X.comp _ _ _))

theorem Parallel.map {e : Bool → (X.obj z).obj 0} (p : Parallel X e) (f : Transform X Y) :
    Parallel Y (fun i => (f.val z).app (e i)) := by
  cases p with
  | point => exact .point _
  | faces r h =>
    exact .faces r (fun i => (f.natural _ _).symm.trans
      ((congrArg (f.val _).app (h i)).trans (f.natural _ _)))

variable {T : Pre (theta (n+1))} {a b : (ob (C := theta n) T).obj 0}

theorem Parallel.suspend {e : Bool → ((hom T a b).obj z).obj 0}
    (p : Parallel (hom T a b) e) :
    Parallel T (z := susp z) (fun i => (e i).val) := by
  cases p with
  | point e =>
    refine .faces (Disks.first n) ?_
    intro i
    cases i
    · exact (e false).property.1.trans (e true).property.1.symm
    exact (e false).property.2.trans (e true).property.2.symm
  | faces r h =>
    exact .faces (n := n+1) r.next (fun i => congrArg Subtype.val (h i))

end Classified

end
end WeakUnits.Theta.Indexed
