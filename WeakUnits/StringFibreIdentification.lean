module
public import WeakUnits.SimplexStringValues
public import WeakUnits.ObjectStringFibres

@[expose] public section

/-! # Identification of inner presheaves natural in string operators and family maps -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

namespace Bundle
abbrev labelled (M : Bundle C) : Diagram C := (sections C).obj M

def detect (M : Bundle C) (z : Points (objects M) n 0) (x : C.Obj) :
    SimpIso ((Diagram.value (labelled M) z).obj x) ((fibre M z).obj x) :=
  Bisimplex.Total.liftedPoint (M.proj.val (n,x)) z

def evaluate (M : Bundle C) :
    Rows.Mor (Diagram.rows (labelled M) 0) (rows M) id where
  val z := ⟨fun x => (detect M z x).to,fun _ _ => rfl⟩
  natural _ _ := rfl

theorem inv_square {X Y U V : Simp} (e : SimpIso X U) (d : SimpIso Y V)
    (a : Map X Y) (b : Map U V) (h : a.thenMap d.to = e.to.thenMap b) (t : U.obj k) :
    d.inv.app (b.app t) = a.app (e.inv.app t) := by
  refine Eq.trans (congrArg d.inv.app ?_) (d.left _)
  exact (congrArg b.app (e.right t).symm).trans
    (congrArg (fun f => Map.app f (e.inv.app t)) h.symm)

def insert (M : Bundle C) :
    Rows.Mor (rows M) (Diagram.rows (labelled M) 0) id where
  val z :=
    { val := fun x => (detect M z x).inv
      natural := fun {x y _} a t => inv_square (detect M z y) (detect M z x)
        ((Diagram.value (labelled M) z).act a) ((fibre M z).act a) rfl t }
  natural u z := Transform.ext fun x _ t => inv_square
    (detect M z x) (detect M (z ∘ atV u) x)
    ((Diagram.move (labelled M) u z).val x) ((move M u z).val x) rfl t

theorem evaluate_weak (M : Bundle C) : (evaluate M).Weak :=
  fun z x => HEquiv.of_iso (detect M z x)

theorem insert_evaluate (M : Bundle C) (z : Points (objects M) n 0) :
    ((insert M).val z).thenMap ((evaluate M).val z) = Transform.id (fibre M z) :=
  Transform.ext fun x _ t => (detect M z x).right t

theorem evaluate_insert (M : Bundle C) (z : Points (objects M) n 0) :
    ((evaluate M).val z).thenMap ((insert M).val z) =
      Transform.id (Diagram.value (labelled M) z) :=
  Transform.ext fun x _ t => (detect M z x).left t

theorem evaluate_map (f : M.Hom N) (z : Points (objects M) n 0) :
    ((evaluate M).val z).thenMap ((induced f).val z) =
      ((Diagram.induced ((sections C).map f) 0).val z).thenMap
        ((evaluate N).val (Map.app f.base ∘ z)) := rfl

end Bundle

end
end WeakUnits.Theta.Positive.Rect.Algebra
