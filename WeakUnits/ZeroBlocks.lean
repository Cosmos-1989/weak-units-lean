module
public import WeakUnits.BlockCofinality
public import WeakUnits.BlockEvaluation

@[expose] public section

/-! # The standard shape with no repeated slots and evaluation at the identity -/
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

open Repetition (Term CatAt shape arrow leg top)
variable {S : Shape C} {a b : Term S} {x y z : Vtx S.len → Nat}

open Ordinal (arrowOf arrowOf_inc by_vtx)

def zero (d : Nat) := origin (Vtx d)

theorem zero_inverse (d : Nat) :
    ∃ p : Arrow d (length (zero d)), Increasing p ∧
      p.comp (collapse (zero d)) = Arrow.ident _ ∧
      (collapse (zero d)).comp p = Arrow.ident _ := by
  let j : Vtx d → Vtx (length (zero d)) := fun i => pos (zero d) i 0
  have m : ∀ i k, i < k → j i < j k := fun i k h => separated _ h _ _
  refine ⟨arrowOf j m,arrowOf_inc _ _,by_vtx (fun i => block _ i 0),by_pos ?_⟩
  intro i u
  have w : u = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.isLt))
  subst u
  exact congrArg j (block (zero d) i 0)

theorem zero_inc (d : Nat) : Increasing (collapse (zero d)) := by
  obtain ⟨p,_,_,e⟩ := zero_inverse d
  exact Increasing.cancel (g := p) (e.symm ▸ Increasing.ident _)

def reduced (S : Shape C) : Term S := entry S (zero S.len)

def fromCell (S : Shape C) : (reduced S).To (top S) :=
  ⟨project S _,⟨(outer_project S _).symm ▸ zero_inc _,fun _ _ _ => trivial⟩,Theta.right _⟩

theorem both (S : Shape C) : ∃ w : (top S).To (reduced S),
    w.mul (fromCell S) = Slice.unit _ ∧ (fromCell S).mul w = Slice.unit _ := by
  obtain ⟨p,h,l,r⟩ := zero_inverse S.len
  obtain ⟨w,e⟩ := lifts (top S) p h l
  refine ⟨w,Slice.To.ext w.comm,ext ?_⟩
  exact (congr (congrArg Arrow.comp (outer_project S (zero S.len))) e).trans r

theorem zero_iso (D : Diagram (CatAt S)) : HEquiv (D.res (fromCell S)) := by
  obtain ⟨w,l,r⟩ := both S
  exact ⟨D.res w,.of_eq (Map.ext fun t => (D.comp w (fromCell S) t).trans
    ((congrArg (fun f => (D.res f).app t) l).trans (D.unit _))),
    .of_eq (Map.ext fun t => (D.comp (fromCell S) w t).trans
      ((congrArg (fun f => (D.res f).app t) r).trans (D.unit _)))⟩

theorem recover (D : Diagram (CatAt S))
    (e : HEquiv ((D.reindex (includeBlocks S)).eval (origin (Vtx S.len)))) :
    HEquiv (D.eval (top S)) :=
  by
    have w : (D.restrict (includeBlocks S)).thenMap
        ((D.reindex (includeBlocks S)).eval (origin (Vtx S.len))) = D.eval (reduced S) := by
      apply Map.ext
      intro n t
      apply eq_of_heq
      exact (congrArg (fun p => (Sigma.mk p (t.val p (Arrow.ident n)) :
        Σ p : Bar.String (CatAt S) n, (D.obj p.first).obj n))
          (Bar.String.post_const (origin (Vtx S.len)) n (includeBlocks S)) |> Sigma.mk.inj).2
    exact HEquiv.cancel_right (zero_iso D)
      (HEquiv.transport (.step (D.transfer (fromCell S))) (w ▸ ((cofinal D).comp e)))

theorem eval_top (D : Diagram (CatAt S)) {E : Vtx S.len → Diagram ord}
    (p : Bar.Diagram.NatMap (D.reindex (includeBlocks S)) (base E))
    (c : ∀ i, FreeAnchor (E i)) (k : ∀ j, KanFibration (p.val j))
    (a : Bar.Diagram.Deform.CartesianAlong p (includeAll _))
    (b : Bar.Diagram.Deform.CartesianAlong p (tip _)) : HEquiv (D.eval (top S)) :=
  recover D (evaluation p c k a b)

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
