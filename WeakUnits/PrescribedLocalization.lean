module
public import WeakUnits.ObjectPaths

@[expose] public section

/-! # An equivalence of complete localizations with specified vertex tracks -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices

variable (F : RelFun C D) (h : Ids C) (k : Ids D) (l : WeakLaws D)
  (s : C.Obj → D.Obj) (w : ∀ a, D.Hom (F.obj a) (s a)) (e : ∀ a, D.weak (w a))

structure Transport (F : RelFun C D) (h : Ids C) (k : Ids D) (l : WeakLaws D)
    (s : C.Obj → D.Obj) (w : ∀ a, D.Hom (F.obj a) (s a)) (e : ∀ a, D.weak (w a)) where
  H : Hom (cylinder (CSS.presentation C)) (CSS.presentation D)
  initial : evaluate H 0 = CSS.induced F
  tracks : (cyl (includeObj h)).comp H = path k l w e

theorem exists_transport : Nonempty (Transport F h k l s w e) := by
  obtain ⟨v,a,b⟩ := extend (monic h) (CSS.isComplete D).fibrant (CSS.induced F)
    (path k l w e) (natural F h k)
  exact ⟨v,a,b⟩

namespace Transport
variable {F h k l s w e} (T : Transport F h k l s w e)

def sent := evaluate T.H 1

theorem compatible : Homotopic (CSS.induced F) T.sent :=
  Homotopic.of_edge T.H T.initial rfl

theorem on_vertices : (includeObj h).comp T.sent = selected k s :=
  congrArg (fun q => evaluate q 1) T.tracks

theorem on_objects (x : C.Obj) : T.sent.app (objectOf h x) = objectOf k (s x) :=
  app_eq T.on_vertices (p := obj) (k := 0) x

theorem invertible (c : Equivalence F) : Invertible T.sent :=
  ((standard F h k).mpr c).replace T.compatible

theorem dk (c : Equivalence F) : DK T.sent :=
  MG.dk (CSS.isComplete C) (CSS.isComplete D) (T.invertible c)

def action (x y : C.Obj) : Hom (maps h x y) (maps k (s x) (s y)) :=
  matched T.sent (T.on_objects x) (T.on_objects y)

theorem mapping (c : Equivalence F) (x y : C.Obj) : Invertible (T.action x y) :=
  matched_equivalence (T.dk c) _ _

end Transport

end Vertices
end
end WeakUnits.Rezk.Kan.MG
