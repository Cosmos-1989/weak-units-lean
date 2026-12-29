module
public import WeakUnits.VerticalArrowGrid

@[expose] public section

/-! # The four faces of the homotopy on a single strict arrow -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices

namespace Transport
variable {F : RelFun C D} {h : Ids C} {k : Ids D} {l : WeakLaws D}
  {s : C.Obj → D.Obj} {w : ∀ a, D.Hom (F.obj a) (s a)} {e : ∀ a, D.weak (w a)}
  (T : Transport F h k l s w e) {a b : C.Obj} (f : C.Hom a b)

def diagram : (CSS.presentation D).pt edge 1 :=
  T.H.app (p := edge) (k := 1) (Delta.ident 1,
    (localize h).app (p := edge) (k := 1) (segment (A := C) f))

abbrev image := (T.action a b).app (p := ()) (k := 0)
  ((localizedPoints h a b).app (p := ()) (k := 0) f)

theorem first :
    (CSS.presentation D).res (op (Delta.ident 1)) (Delta.point 0) (T.diagram f) =
      (localize k).app (p := edge) (k := 0) (segment (A := D) (F.map f)) := by
  refine (T.H.nat (op (Delta.ident 1)) (Delta.point 0) _).symm.trans ?_
  exact (app_eq T.initial (p := edge) (k := 0)
    ((localize h).app (p := edge) (k := 0) (segment (A := C) f))).trans
    (congrArg ((localize k).app (p := edge) (k := 0)) (segment_natural F f 0))

theorem last :
    (CSS.presentation D).res (op (Delta.ident 1)) (Delta.point 1) (T.diagram f) =
      (T.image f).val := by
  exact (T.H.nat (op (Delta.ident 1)) (Delta.point 1) (Delta.ident 1,
    (localize h).app (p := edge) (k := 1) (segment (A := C) f))).symm

theorem source :
    (CSS.presentation D).res (op (Delta.point 0)) (Delta.ident 1) (T.diagram f) =
      (CSS.insert D).app (p := obj) (k := 1) (vertical k l (w a) (e a)) := by
  refine (T.H.nat (op (Delta.point 0)) (Delta.ident 1) _).symm.trans ?_
  exact app_eq T.tracks (p := obj) (k := 1) (Delta.ident 1,a)

theorem target :
    (CSS.presentation D).res (op (Delta.point 1)) (Delta.ident 1) (T.diagram f) =
      (CSS.insert D).app (p := obj) (k := 1) (vertical k l (w b) (e b)) := by
  refine (T.H.nat (op (Delta.point 1)) (Delta.ident 1) _).symm.trans ?_
  exact app_eq T.tracks (p := obj) (k := 1) (Delta.ident 1,b)
end Transport

end Vertices
end
end WeakUnits.Rezk.Kan.MG
