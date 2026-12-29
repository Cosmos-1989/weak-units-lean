module
public import WeakUnits.PrescribedLocalization
public import WeakUnits.LocalizedPoints

@[expose] public section

/-! # A weak arrow can run horizontally or vertically in the same relative nerve -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices

variable (h : Ids C) (l : WeakLaws C) {a b : C.Obj} (w : C.Hom a b) (e : C.weak w)

def top (h : Ids C) {a b : C.Obj} (w : C.Hom a b) :=
  column h (segment (A := C) w) 1

def comparison : Transformation (top h w).val (columnAt h b 1 1).val where
  atPos _ (i : Fin 2) := (segment (A := C) w).arrow
    (show i ≤ (1 : Fin 2) from Nat.le_of_lt_succ i.isLt)
  weak := by
    intro _ i
    rcases two i with rfl|rfl
    · exact e
    exact h _
  natural := by
    intro _ _ i j _ k
    exact ((segment (A := C) w).law k _).trans (C.right _).symm

def square : (nerve C).pt edge 1 :=
  prism (A := top h w) (B := columnAt h b 1 1) l (comparison h w e) (same _) Rezk.time

def vertical : (nerve C).pt obj 1 :=
  prism (A := columnAt h a 0 1) (B := columnAt h b 0 1) l (change h w e 0 1) (same _) Rezk.time

theorem row_zero :
    (nerve C).res (op (Delta.ident 1)) (Delta.point 0) (square h l w e) =
      (includeNerve h).app (p := edge) (k := 0) (segment (A := C) w) := rfl

theorem row_one :
    (nerve C).res (op (Delta.ident 1)) (Delta.point 1) (square h l w e) =
      columnAt h b 1 0 := rfl

theorem col_zero :
    (nerve C).res (op (Delta.point 0)) (Delta.ident 1) (square h l w e) =
      vertical h l w e := rfl

theorem col_one :
    (nerve C).res (op (Delta.point 1)) (Delta.ident 1) (square h l w e) =
      columnAt h b 0 1 := by
  apply NerveTest.grid_ext
  · intro s _
    rcases two s with rfl|rfl <;> rfl
  intro s t i j p _
  rcases two s with rfl|rfl <;> rcases two t with rfl|rfl
  · rfl
  · exact congrArg (NerveTest.pack (C := C)) (C.left (C.one b))
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) p)
  · rfl

end Vertices
end
end WeakUnits.Rezk.Kan.MG
