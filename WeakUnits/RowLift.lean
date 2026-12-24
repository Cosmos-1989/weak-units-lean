module
public import WeakUnits.RowFactor

@[expose] public section

/-! # Universal refinement exposing the marked vertical cut -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}

variable {P Q R : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

open Insertion
open Interval
variable {i : Fin P.outer.len} {k : Nat} {W : Weight G} {b : Bool}

theorem coarsen_comp (f : Pasting.Arrow P.outer.len Q.outer.len)
    (g : Pasting.Arrow Q.outer.len R.outer.len) (p : Increasing f) (q : Increasing g)
    (r : Strip G R.shape) :
    coarsen (X := P.shape) (P := Q) f p (coarsen (X := Q.shape) (P := R) g q r) =
      coarsen (X := P.shape) (P := R) (f.comp g) (p.comp q) r :=
  congrArg (Piece.mk _ (A := Native.String.layer (last G) P.outer))
    (Native.String.along_comp (N := last G) (by decide)
      (OrdinalShape.map Q.shape R.shape g) ⟨q,fun _ _ _ => trivial⟩ r.val
      (OrdinalShape.map P.shape Q.shape f) ⟨p,fun _ _ _ => trivial⟩)

theorem coarsen_eq {f g : Pasting.Arrow P.outer.len Q.outer.len} {p : Increasing f} {q : Increasing g}
    (e : f = g) (t : Strip G Q.shape) :
    coarsen (X := P.shape) (P := Q) f p t = coarsen (X := P.shape) (P := Q) g q t := by
  cases e; rfl

namespace Insert
variable {v w : Broadened G P}

theorem between (f : Refines P Q (erase i v) t) {w : l ≤ Q.outer.len}
    (p : level t l w = pos i v) : Between f.arrow i l := by
  obtain ⟨a,c⟩ := crosses i v
  rw [← p,f.coordinate] at a c
  exact ⟨reflect_level t a,reflect_level t c⟩

open Focus
theorem lift (h : holds W b (result P (erase i v))) (r : pos i v = index W b (result P (erase i v)))
    (f : Refines P Q (erase i v) t) (p : Shows (pos i v) t) :
    Nonempty (Refines (longer P) Q v t) := by
  obtain ⟨l,w,q⟩ := p
  have c := between f q
  let g := Insertion.expand f.positive c
  have a : Increasing g := expand_strict f.positive c
  let u : Broadened G P := coarsen (X := (longer P).shape) (P := Q) g a t
  let j : Refines (longer P) Q u t := ⟨g,a,expand_active _ _ f.active,rfl⟩
  have d : erase i u = erase i v :=
    (coarsen_comp (P := P) (Q := longer P) (R := Q) (skipAt i) g (skip_strict i) a t).trans
      ((coarsen_eq (P := P) (Q := Q) (p := (skip_strict i).comp a) (q := f.positive)
        (erase_new f.positive c) t).trans f.value)
  have e : pos i u = pos i v :=
    (j.coordinate _ (Nat.le_succ_of_le i.isLt)).trans
      ((by_index t (c := w) (inserted f.positive c)).trans q)
  exact ⟨⟨g,a,j.active,Insert.unique W b d e h r⟩⟩

end Insert

end Band

end
end WeakUnits.Cells.Plane
