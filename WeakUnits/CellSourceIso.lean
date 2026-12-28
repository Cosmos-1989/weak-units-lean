module
public import WeakUnits.CellModel
public import WeakUnits.RelativeIsomorphism

@[expose] public section

/-! # A strict relative isomorphism with the original realization source -/

namespace WeakUnits.Cells.Native.CellModel
open Tower (Strict)
open Tower.Strict (Marked)
open Ordinary (Relative RelFun)
noncomputable section
variable {n : Nat}

def ofModel (X : Globular.Model 4) : Model 4 := ⟨X.val,(J.cellular_iff _).mpr X.property⟩
def toModel (X : Model 4) : Globular.Model 4 := ⟨X.val,recursive X⟩

def ofArrow {X Y : Globular.Model 4} (p : Globular.Arrow X Y) :
    Arrow (ofModel X) (ofModel Y) :=
  ⟨p.code,(Strict.marked_cells X.property Y.property p.read).mp p.marked⟩

def toArrow {X Y : Model 4} (p : Arrow X Y) : Globular.Arrow (toModel X) (toModel Y) :=
  ⟨p.code,p.marked⟩

def ofGlobular : RelFun (Globular.source 4) (source 4) where
  obj := ofModel
  map := ofArrow
  one _ := rfl
  mul _ _ := rfl
  weak {_ Y} p := (Strict.dk_cells Y.property p.read).mp

def toGlobular : RelFun (source 4) (Globular.source 4) where
  obj := toModel
  map := toArrow
  one _ := rfl
  mul _ _ := rfl
  weak {_ Y} p := (Strict.dk_cells (recursive Y) p.read).mpr

theorem iso : Rezk.Kan.RelativeIso ofGlobular where
  injective _ _ h := Subtype.ext (congrArg (fun X : Model 4 => X.val) h)
  surjective X := ⟨toModel X,rfl⟩
  faithful {X Y} _ _ h := congrArg (@toArrow (ofModel X) (ofModel Y)) h
  full p := ⟨toArrow p,rfl⟩
  reflects {_ Y} p := (Strict.dk_cells Y.property p.read).mpr

theorem of_to : ofGlobular.follow toGlobular = RelFun.identity (Globular.source 4) :=
  Rezk.Kan.Selected.eq _ _ rfl (fun _ => HEq.rfl)

theorem to_of : toGlobular.follow ofGlobular = RelFun.identity (source 4) :=
  Rezk.Kan.Selected.eq _ _ rfl (fun _ => HEq.rfl)

end
end WeakUnits.Cells.Native.CellModel
