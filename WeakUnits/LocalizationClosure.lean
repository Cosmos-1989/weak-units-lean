module
public import WeakUnits.ClosureParameters

@[expose] public section

/-! # Closing the marks changes neither the localization nor any lifting test -/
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

variable {p : Hom (ordinary (close C)) A}

theorem along_widen (U : Part T) (a : Hom (Param A U.obj) Z)
    (b : Hom (Param (ordinary (close C)) T) Z) :
    Along ((widen C).comp p) U a ((tensorMap (widen C) T).comp b) ↔ Along p U a b := by
  constructor
  · rintro ⟨w,r,s⟩
    exact ⟨w,r,congrArg (Hom.comp (tensorMap (forget C) T)) s⟩
  rintro ⟨w,r,s⟩
  exact ⟨w,r,congrArg (Hom.comp (tensorMap (widen C) T)) s⟩

theorem localizes_widen : Localizes ((widen C).comp p) ↔ Localizes p := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro Z d T U a b m
    have e := congrArg (Hom.comp (tensorMap (widen C) U.obj)) m
    exact (along_widen U a b).symm.trans
      ((h.2 d U a ((tensorMap (widen C) T).comp b) e).trans (valid_widen (target.mp d) b))
  intro h
  refine ⟨h.1,?_⟩
  intro Z d T U a b m
  let v := (tensorMap (forget C) T).comp b
  have e := congrArg (Hom.comp (tensorMap (forget C) U.obj)) m
  exact (along_widen (p := p) U a v).trans
    ((h.2 d U a v e).trans (valid_widen (target.mp d) v).symm)

theorem localizes_forget : Localizes ((forget C).comp i) ↔ Localizes i :=
  (localizes_widen (p := (forget C).comp i)).symm

end
end WeakUnits.Rezk.Kan.MG.Closure
