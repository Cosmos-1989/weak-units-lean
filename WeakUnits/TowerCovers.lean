module
public import WeakUnits.CanonicalCoverage
public import WeakUnits.CellMorphisms

@[expose] public section

/-! # Strict covers with surjective lower layers and bijective top layer -/

namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Labels.Joint (individual Dense)
open Recognition (Covers)
open Coord
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n}

def FibreCover : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap S T} → {X : Tower w S n} → {Y : Tower w T n} → Strict f X Y → Prop
  | _,_,_,_,_,_,_,_,_,.last m => ∀ a, Function.Injective (m.val a) ∧ Function.Surjective (m.val a)
  | _,_,_,_,_,_,_,_,_,.step m q => (∀ a, Function.Surjective (m.val a)) ∧ FibreCover q

theorem FibreCover.surj {p : Strict f X Y} (s : FibreCover p) (a : B) :
    Function.Surjective ((head p).val a) := by
  cases p with
  | last => exact (s a).2
  | step => exact s.1 a

theorem FibreCover.dk {p : Strict f X Y} (s : FibreCover p) (v : Y.Recursive) : p.cellDK := by
  induction p with
  | last => exact s
  | step p q ih =>
    refine ⟨?_,ih s.2 v.tail⟩
    intro a y
    obtain ⟨x,rfl⟩ := s.1 a y
    exact ⟨x,(classes v _ _ _).mp rfl⟩

def pre (p : Strict f X Y) {Z : C → Pre (theta n)} (q : Recognition.Family Y Z) :
    Recognition.Family X (fun a => Z (f.map a)) :=
  fun a => (p.onNerve.mor a).seq (q _)

theorem congr_coverage {Z Z' : B → Pre (theta n)} {q : Recognition.Family X Z}
    {q' : Recognition.Family X Z'} (k : ∀ a, Z a = Z' a) (e : ∀ a, HEq (q a) (q' a)) :
    Covers X q ↔ Covers X q' := by
  cases funext k
  exact iff_of_eq (congrArg (Covers X) (funext fun a => eq_of_heq (e a)))

theorem hom_eq {Z : Pre (theta (n+1))} {K : Space (site n)}
    {s t s' t' : (ob (C := theta n) Z).obj 0}
    {q : Mor K (restrict (site n) (Outer.Action.hom Z s t))}
    {q' : Mor K (restrict (site n) (Outer.Action.hom Z s' t'))}
    (l : s = s') (r : t = t') (e : ∀ i m (x : (K.obj i).obj m),
      ((q.val i).app x).val = ((q'.val i).app x).val) : HEq q q' := by
  subst s' t'
  exact heq_of_eq (Mor.ext fun i m x => Subtype.ext (e i m x))

end
end WeakUnits.Cells.Native.Tower.Strict
