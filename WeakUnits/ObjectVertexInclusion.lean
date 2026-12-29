module
public import WeakUnits.VertexHomotopyExtension

@[expose] public section

/-! # The discrete object set as a subspace of the completed relative nerve -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices

variable {I : Type 1}

def discrete (I : Type 1) : Space.{1} 1 where
  pt _ _ := I
  res _ _ a := a
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def chain (C : Relative.{1,0}) : Hom (discrete C.Obj) (ordinary C) :=
  ⟨fun {p _} x => (objectChain C x).pull (Delta.drop p.1),fun _ _ _ => rfl⟩

theorem mono (C : Relative.{1,0}) : Mono (chain C) :=
  fun p _ _ _ h => congrArg (fun x : Chain C p.1 => x.point 0) h

abbrev includeObj (d : Ids C) := (chain C).comp (localize d)

theorem monic (d : Ids C) : Mono (includeObj d) :=
  fun p k _ _ h => mono C p k (localized_mono d p k h)

theorem unique {u v : Hom (discrete I) X}
    (e : ∀ i, u.app (p := obj) (k := 0) i = v.app (p := obj) (k := 0) i) : u = v := by
  apply Hom.ext
  intro p k x
  exact (u.nat (Op.drop p) (Delta.drop k) x).trans
    ((congrArg (X.res (Op.drop p) (Delta.drop k)) (e x)).trans
      (v.nat (Op.drop p) (Delta.drop k) x).symm)

def selected (d : Ids C) (s : I → C.Obj) : Hom (discrete I) (CSS.presentation C) :=
  (Hom.mk (X := discrete I) (Y := discrete C.Obj) (fun i => s i) (fun _ _ _ => rfl)).comp
    (includeObj d)

theorem value (d : Ids C) (s : I → C.Obj) (i : I) :
    (selected d s).app (p := obj) (k := 0) i = objectOf d (s i) := rfl

theorem natural (F : RelFun C D) (h : Ids C) (d : Ids D) :
    (includeObj h).comp (CSS.induced F) = selected d F.obj :=
  unique (on_objects F h d)

end Vertices
end
end WeakUnits.Rezk.Kan.MG
