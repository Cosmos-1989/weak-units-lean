module
public import WeakUnits.ArrowSquares

@[expose] public section

/-! # Extending prescribed edge representatives to a single map while fixing the vertices -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

variable {s : C.Obj → Object X} {a b : C.Obj} {U V : Values C X s}
  (d : Fibrant X) (p : agrees U V)

def original (a : C.Obj) : (sk C).obj.pt obj 1 :=
  ⟨objectChain C a,segment (A := C) (C.one a),Delta.point 0,rfl⟩

theorem at_vertex (a : C.Obj) :
    (squares d p).fill.app (p := obj) (k := 1) (Delta.ident 1,original a) =
      X.res (op (Delta.ident 0)) (Delta.drop 1) (s a) :=
  ((squares d p).run_eq (p := obj) (Delta.ident 1) (original a)
    (segment (A := C) (C.one a)) (Delta.point 0) rfl).trans
      (side d p (segment (A := C) (C.one a)) 0)

abbrev inclusion (j : Hom (ordinary C) Y) := (incl (sk C)).comp j

variable (j : Hom (ordinary C) Y) (g : Hom Y X) (r : At (j.comp g) s)

structure Extension (d : Fibrant X) (j : Hom (ordinary C) Y) (g : Hom Y X)
    (r : At (j.comp g) s) (p : agrees (fromMap (j.comp g) r) V) where
  H : Hom (cylinder Y) X
  start : evaluate H 0 = g
  tracks : (cyl (inclusion j)).comp H = (squares d p).fill

theorem extend (m : Mono j) (p : agrees (fromMap (j.comp g) r) V) :
    Nonempty (Extension d j g r p) := by
  have i : Mono (inclusion j) := fun q k _ _ e => Subtype.ext (m q k e)
  obtain ⟨v,h,b⟩ := Vertices.extend i d g (squares d p).fill (initial d _ r p).symm
  exact ⟨v,h,b⟩

namespace Extension
variable {j g r d} {p : agrees (fromMap (j.comp g) r) V} (E : Extension d j g r p)

abbrev sent := evaluate E.H 1

theorem homotopy : Homotopic g E.sent := .of_edge E.H E.start rfl

theorem on_arrow (f : C.Hom a b) :
    (j.comp E.sent).app (p := edge) (k := 0) (segment (A := C) f) = (V.arrow f).val :=
  (app_eq E.tracks (p := edge) (k := 0)
    (Delta.point 1,generator (segment (A := C) f) 0)).trans (final_edge d p f)

theorem stationary (a : C.Obj) :
    E.H.app (p := obj) (k := 1) (Delta.ident 1,j.app (p := obj) (k := 1) (objectChain C a)) =
      X.res (op (Delta.ident 0)) (Delta.drop 1) (s a) :=
  (app_eq E.tracks (p := obj) (k := 1) (Delta.ident 1,original a)).trans (at_vertex d p a)

end Extension

end Edges
end
end WeakUnits.Rezk.Kan.MG
