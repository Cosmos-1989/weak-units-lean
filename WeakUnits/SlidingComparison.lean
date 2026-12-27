module
public import WeakUnits.SlideDivision
public import WeakUnits.HorizontalLemma

@[expose] public section

/-! # The starting functor agrees on objects and on all presentation maps -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

variable {f : Subst G K}

open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
open Picture
variable {p : Alphabet.Word (two G)}
namespace Slide
variable (s : Slide f (readDisk p))

theorem column_eq (d : Division (readDisk p)) :
    f.picture (ofDivision (p := p) d) = ofDivision (p := f.word p) (d.mappedBy f) := by
  have aux {R : Profile 2} (k : R.large) (a b : Label K R)
      (i : product a = readDisk (f.word p)) (j : product b = readDisk (f.word p)) (e : a = b) :
      (⟨R,k,a,i⟩ : Picture (f.word p)) = ⟨R,k,b,j⟩ := by cases e; rfl
  exact aux _ _ _ _ _ (f.on_column d.labels)

def source {p : Alphabet.Word (two G)} (h : Seamless (readDisk p)) :=
  Bar.seq (ofActual p) (compress h)

def target (p : Alphabet.Word (two G)) := Bar.seq (expand p) (toActual p)

theorem first_obj (h : Seamless (readDisk p)) (v : Presentation p) :
    (Picture.read ((Term.change f.nerve p).obj v)) =
      ofDivision (p := f.word p) ((Division.sweep s (.point (area (readDisk p)))).obj
        ((source h).obj v)) := by
  refine Eq.trans ?_ (congrArg (ofDivision (p := f.word p))
    (Division.sweep_start ((source h).obj v) s).symm)
  refine Eq.trans ?_ (column_eq (p := p) (f := f) ((source h).obj v))
  have e : ofDivision (p := p) ((source h).obj v) = Picture.read v :=
    (all_columns h (Picture.read v)).choose_spec
  rw [e]
  exact (congrArg Picture.read ((congrArg (Term.change f.nerve p).obj
    (Subst.Lifts.actual_read v).symm).trans (f.actual (Picture.read v)).symm)).trans
      (Subst.Lifts.read_actual _)

theorem start_eq (h : Seamless (readDisk p)) (q : Seamless (f.act (readDisk p))) :
    Term.change f.nerve p = Bar.seq (Bar.seq (source h)
      (Division.sweep s (.point (area (readDisk p))))) (target (f.word p)) := by
  have e : Bar.seq (Term.change f.nerve p) (ofActual (f.word p)) =
      Bar.seq (Bar.seq (source h) (Division.sweep s (.point (area (readDisk p)))))
        (expand (f.word p)) := by
    apply Bar.fun_ext (s.first_obj h)
    intro x y u
    have aux {a b c d : Picture (f.word p)} (i : a = c) (j : b = d)
        (g : (category (f.word p)).Hom a b) (k : (category (f.word p)).Hom c d) : HEq g k := by
      cases i; cases j
      exact heq_of_eq (thin (p := f.word p) q a b g k)
    exact aux (s.first_obj h x) (s.first_obj h y) _ _
  have u := congrArg (fun F => Bar.seq F (toActual (f.word p))) e
  change Bar.seq (Term.change f.nerve p) (Bar.seq (ofActual (f.word p)) (toActual (f.word p))) = _ at u
  rw [read_actual_inv] at u
  exact u

end Slide

end Panel

end
end WeakUnits.Cells.Plane
