module
public import WeakUnits.NormalizedVerticalPath

@[expose] public section

/-! # Normalized edge prescriptions and the ones read from a map of nerves -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

theorem segment_unit (C : Relative.{1,0}) (a : C.Obj) :
    segment (A := C) (C.one a) = (objectChain C a).pull (Delta.drop 1) :=
  recover ((objectChain C a).pull (Delta.drop 1))

structure Values (C : Relative.{1,0}) (X : Space.{1} 1) (s : C.Obj → Object X) where
  arrow : ∀ {a b}, C.Hom a b → (fixedHom X (s a) (s b)).pt () 0
  unit : ∀ a, (arrow (C.one a)).val = identity X (s a)

variable {s : C.Obj → Object X} {a b : C.Obj}

def At (g : Hom (ordinary C) X) (s : C.Obj → Object X) :=
  ∀ a, g.app (p := obj) (k := 0) (objectChain C a) = s a

def fromMap (g : Hom (ordinary C) X) (r : At g s) : Values C X s where
  arrow {a b} f := (matched g (r a) (r b)).app
    ((ordinaryPoints C a b).app (p := ()) (k := 0) f)
  unit a := by
    change g.app (p := edge) (k := 0) (segment (A := C) (C.one a)) = _
    rw [segment_unit]
    exact (g.nat (op (Delta.drop 1)) (Delta.ident 0) (objectChain C a)).trans
      (congrArg (identity X) (r a))

def agrees (U V : Values C X s) :=
  ∀ {a b} (f : C.Hom a b), cls (fixedHom X (s a) (s b)) (U.arrow f) =
    cls (fixedHom X (s a) (s b)) (V.arrow f)

variable {U V : Values C X s} (d : Fibrant X) (p : agrees U V)

def along (f : C.Hom a b) :=
  path (TupleFrame.fibrant_tuple d _) (p f)

theorem along_one (a : C.Obj) : (along d p (C.one a)).value.val =
    X.res (op (Delta.drop 1)) (Delta.drop 1) (s a) := by
  have h : U.arrow (C.one a) = V.arrow (C.one a) :=
    Subtype.ext ((U.unit a).trans (V.unit a).symm)
  rw [(along d p (C.one a)).constant h]
  change X.res (op (Delta.ident 1)) (Delta.drop 1) (U.arrow (C.one a)).val = _
  rw [U.unit]
  exact X.comp _ _ _ _ _

end Edges
end
end WeakUnits.Rezk.Kan.MG
