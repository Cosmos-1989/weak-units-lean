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
variable {n : Nat} [J.UpToFour n]

def ofModel (X : Globular.Model n) : Model n := ⟨X.val,(J.cellular_iff _).mpr X.property⟩
def toModel (X : Model n) : Globular.Model n := ⟨X.val,recursive X⟩

def ofArrow {X Y : Globular.Model n} (p : Globular.Arrow X Y) :
    Arrow (ofModel X) (ofModel Y) :=
  ⟨p.code,(Strict.marked_cells X.property Y.property p.read).mp p.marked⟩

def toArrow {X Y : Model n} (p : Arrow X Y) : Globular.Arrow (toModel X) (toModel Y) :=
  ⟨p.code,p.marked⟩

def ofGlobular : RelFun (Globular.source n) (source n) where
  obj := ofModel
  map := ofArrow
  one _ := rfl
  mul _ _ := rfl
  weak {_ Y} p := (Strict.dk_cells Y.property p.read).mp

def toGlobular : RelFun (source n) (Globular.source n) where
  obj := toModel
  map := toArrow
  one _ := rfl
  mul _ _ := rfl
  weak {_ Y} p := (Strict.dk_cells (recursive Y) p.read).mpr

theorem iso : Rezk.Kan.RelativeIso (ofGlobular (n := n)) where
  injective _ _ h := Subtype.ext (congrArg (fun X : Model n => X.val) h)
  surjective X := ⟨toModel X,rfl⟩
  faithful {X Y} _ _ h := congrArg (@toArrow n _ (ofModel X) (ofModel Y)) h
  full p := ⟨toArrow p,rfl⟩
  reflects {_ Y} p := (Strict.dk_cells Y.property p.read).mpr

theorem of_to : ofGlobular.follow toGlobular = RelFun.identity (Globular.source n) :=
  Rezk.Kan.Selected.eq _ _ rfl (fun _ => HEq.rfl)

theorem to_of : toGlobular.follow ofGlobular = RelFun.identity (source n) :=
  Rezk.Kan.Selected.eq _ _ rfl (fun _ => HEq.rfl)

end
end WeakUnits.Cells.Native.CellModel
