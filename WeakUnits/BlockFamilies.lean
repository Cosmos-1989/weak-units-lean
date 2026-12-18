module
public import WeakUnits.ZeroBlocks
public import WeakUnits.FibrewiseEvaluation

@[expose] public section

/-! # Evaluation for repeat diagrams with an arbitrary Kan space of labels -/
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

open Bar.Diagram (NatMap)
open Bar.Diagram.Deform (along CartesianAlong)
variable (E : Diagram ord) (i : I)

structure Anchored (E : Diagram ord) (Z : Simp) extends E.Base Z where
  labels : KanObject Z
  fib : ∀ j, KanFibration (proj j)
  each : ∀ z, FreeAnchor (toBase.atPoint z)

theorem entries_equiv {Z : Simp} (A : Anchored E Z) :
    HEquiv ((entries E i).eval (origin I)) :=
  (A.toBase.reindex (coord i)).eval_by_fibres _ (includeAll I) (tip I)
    A.labels (fun j => A.fib (j i)) (fun z => remove_anchor _ i (A.each z))

theorem families {E : I → Diagram ord} {Z : I → Simp} (A : ∀ i, Anchored (E i) (Z i)) :
    HEquiv ((base E).eval (origin I)) :=
  Bar.Diagram.product_eval _ _ (fun i j =>
    KanFibration.domain ((A i).fib (j i)) (A i).labels) (fun i => entries_equiv _ i (A i))

open Repetition (CatAt top)
variable {S : Shape C}

theorem recover_family (D : Diagram (CatAt S)) {E : Vtx S.len → Diagram ord}
    {Z : Vtx S.len → Simp} (A : ∀ i, Anchored (E i) (Z i))
    (p : NatMap (D.reindex (includeBlocks S)) (base E))
    (l : ∀ j, KanFibration (p.val j))
    (a : CartesianAlong p (includeAll _)) (b : CartesianAlong p (tip _)) :
    HEquiv (D.eval (top S)) :=
  recover D (Bar.Diagram.Deform.restriction_equiv p _ _ _ l (fun j =>
    Pasting.Families.kan (fun i => KanFibration.domain ((A i).fib (j i)) (A i).labels))
    a b (families A))

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
