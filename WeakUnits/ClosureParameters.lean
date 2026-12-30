module
public import WeakUnits.CloseDiagramComparison

@[expose] public section

/-! # The same inverting families before and after closing the markings -/
namespace WeakUnits.Rezk.Kan.MG.Closure
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Rows (act)
noncomputable section
variable {C D : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {a b c : C.Obj} {f : C.Hom a b} {g : C.Hom b c}
open Universal (Localizes)
open Universal (Param Valid tensorMap face Along target coherent_iff)
variable {T : Space.{0} 0}

abbrev widen (C : Relative.{1,0}) := onOrdinary (includeMarks C)

def forget (C : Relative.{1,0}) : Hom (ordinary (close C)) (ordinary C) where
  app x := ⟨x.point,x.arrow,x.unit,x.law⟩
  nat _ _ _ := rfl

theorem before (C) : (widen C).comp (forget C) = Hom.id _ := rfl
theorem after (C) : (forget C).comp (widen C) = Hom.id _ := rfl

theorem valid_widen (d : CSS.Complete Z)
    (b : Hom (Param (ordinary (close C)) T) Z) :
    Valid ((tensorMap (widen C) T).comp b) ↔ Valid b := by
  constructor
  · intro v x h t
    let p : Hom (ordinary C) (Param (ordinary (close C)) T) := {
      app := fun {_ k} y => ((widen C).app y,T.res () (Delta.drop k) t)
      nat := fun _ s _ => Prod.ext rfl (T.comp () () s (Delta.drop _) t).symm }
    have e : T.res (p := ()) () (Delta.drop 0) t = t := by
      rw [← Delta.to_zero (Delta.ident 0)]
      exact T.ident _
    have a (y : Chain C 1) :
        (p.comp b).app (p := edge) (k := 0) y =
          b.app (p := edge) (k := 0) ((widen C).app y,t) :=
      congrArg (fun z => b.app (p := edge) (k := 0) ((widen C).app y,z)) e
    have k : InvertsMarks (p.comp b) := by
      intro y w
      rw [a y]
      exact (coherent_iff d).mp (v y w t)
    have u := h d _ k
    unfold tested at u
    rw [a] at u
    have m : (widen C).app (p := edge) (k := 0)
        (segment (A := C) (x.arrow (by decide : (0 : Fin 2) ≤ 1))) = x :=
      (segment_natural (includeMarks C) _ 0).trans (recover x)
    rw [m] at u
    exact (coherent_iff d).mpr u
  exact fun v x h t => v ((widen C).app (p := edge) (k := 0) x)
    (carries (includeMarks C) x h) t

end
end WeakUnits.Rezk.Kan.MG.Closure
