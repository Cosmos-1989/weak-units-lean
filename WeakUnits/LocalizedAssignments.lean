module
public import WeakUnits.StationaryVertices

@[expose] public section

/-! # Normalized assignments to the arrows of the source category -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

open Vertices (Transport)
variable {F : RelFun C D} {h : Ids C} {l : Ids D} {d : WeakLaws D}
  {s : C.Obj → D.Obj} {w : ∀ a, D.Hom (F.obj a) (s a)} {e : ∀ a, D.weak (w a)}
  (T : Transport F h l d s w e)

structure Assignment (C D : Relative.{1,0}) (s : C.Obj → D.Obj) where
  map : ∀ {a b}, C.Hom a b → D.Hom (s a) (s b)
  unit : ∀ a, map (C.one a) = D.one (s a)

variable (M : Assignment C D s) {a b : C.Obj}

abbrev localized (l : Ids D) {x y : D.Obj} (f : D.Hom x y) :=
  (localizedPoints l x y).app (p := ()) (k := 0) f

def Assignment.values (l : Ids D) : Values C (CSS.presentation D) (objectOf l ∘ s) where
  arrow f := localized l (M.map f)
  unit a := by
    rw [M.unit]
    change (localize l).app (p := edge) (k := 0) (segment (A := D) (D.one (s a))) = _
    rw [segment_unit]
    exact (localize l).nat (op (Delta.drop 1)) (Delta.ident 0) (objectChain D (s a))

def Prescribes :=
  ∀ {a b} (f : C.Hom a b), T.image f = localized l (M.map f)

def Admissible :=
  ∀ {a b} (f : C.Hom a b), cls (maps l (s a) (s b)) (T.image f) =
    cls (maps l (s a) (s b)) (localized l (M.map f))

def marks : Values C (CSS.presentation D) (objectOf l ∘ s) :=
  fromMap ((localize h).comp T.sent) (s := objectOf l ∘ s) T.on_objects

theorem read (f : C.Hom a b) : (marks T).arrow f = T.image f := rfl

theorem admissible (r : Admissible T M) : agrees (marks T) (M.values l) :=
  fun f => r f

end Edges
end
end WeakUnits.Rezk.Kan.MG
