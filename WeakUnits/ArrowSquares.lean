module
public import WeakUnits.ArrowPrescriptions

@[expose] public section

/-! # A coherent homotopy on the first skeleton with any compatible representative on each edge -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

variable {s : C.Obj → Object X} {a b : C.Obj} {U V : Values C X s}
  (d : Fibrant X) (p : agrees U V)

abbrev hyp : (0 : Fin 2) ≤ 1 := by decide

def square (x : Chain C 1) := (along d p (x.arrow hyp)).value.val

theorem side (x : Chain C 1) (i : Fin 2) :
    X.res (op (Delta.point i)) (Delta.ident 1) (square d p x) =
      X.res (op (Delta.ident 0)) (Delta.drop 1) (s (x.point i)) := by
  rcases two i with rfl|rfl
  · exact (along d p (x.arrow hyp)).value.property 0
  exact (along d p (x.arrow hyp)).value.property 1

theorem flat (x : Chain C 1) (i : Fin 2) :
    square d p (x.pull (const 1 i)) =
      X.res (op (const 1 i)) (Delta.ident 1) (square d p x) := by
  change (along d p (x.arrow (Fin.le_refl i))).value.val = _
  rw [x.unit,along_one]
  have b := congrArg (X.res (op (Delta.drop 1)) (Delta.ident 1)) (side d p x i)
  erw [X.comp,X.comp] at b
  exact b.symm

def squares : Squares C X := ⟨square d p,flat d p⟩

theorem initial (g : Hom (ordinary C) X) (r : At g s) (p : agrees (fromMap g r) V) :
    evaluate (squares d p).fill 0 = (incl (sk C)).comp g := by
  apply Squares.at_end
  intro x
  exact (congrArg Subtype.val (along d p (x.arrow hyp)).start).trans
    (congrArg (g.app (p := edge) (k := 0)) (recover x))

theorem final_edge (f : C.Hom a b) :
    (evaluate (squares d p).fill 1).app (p := edge) (k := 0)
      (generator (segment (A := C) f) 0) = (V.arrow f).val :=
  ((squares d p).at_generator (segment (A := C) f) (Delta.point 1)).trans
    (congrArg Subtype.val (along d p f).finish)

end Edges
end
end WeakUnits.Rezk.Kan.MG
