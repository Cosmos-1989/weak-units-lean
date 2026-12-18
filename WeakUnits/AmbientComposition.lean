module
public import WeakUnits.AmbientFunctor

@[expose] public section

/-! # Identity and composite transfers on selected families -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

open Cells
namespace Ambient
variable {U : Ambient C} {V : Ambient D} {W : Ambient E} {x : (theta 4).Obj}

namespace Transfer
variable (h : Transfer U V) (k : Transfer V W)

def id (U : Ambient C) : Transfer U U :=
  ⟨Map₃.ident C,reflMap U.nerve,fun _ => rfl⟩

def seq (h : Transfer U V) (k : Transfer V W) : Transfer U W :=
  ⟨h.gen.seq k.gen,h.map.seq k.map,fun t => (congrArg k.map.app (h.lower t)).trans (k.lower _)⟩

theorem map_id (U : Ambient C) : (id U).strictMap = StrictMap.ident U.selected := rfl

theorem map_seq : (h.seq k).strictMap = h.strictMap.seq k.strictMap := rfl

theorem ext {u v : Transfer U V} (m : u.gen = v.gen) (a : u.map = v.map) : u = v := by
  cases u
  cases v
  dsimp only at m a
  cases m
  cases a
  rfl
end Transfer
end Ambient
end
end WeakUnits.Rewriting.Computad
