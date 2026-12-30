module
public import Geometry.ExtensionHomeomorphism

@[expose] public section

/-! # Fixed-boundary maps of the interval are exactly the fibres of the based path object -/
namespace WeakUnits.Geometry.RelativePaths
open CategoryTheory Opposite
open scoped Simplicial unitInterval
open Pasting Holonomy
open Pasting.Arc (atEnd)
noncomputable section
variable {X Y : Pasting.Simp} {p : Pasting.Map X Y}
    {e : Fin 2 → X.obj 0} {u : Y.obj 1}
open Arc (border across)
open Fillers.FixedMaps (maps push overAt ground restore)
open Theta.Indexed (Extensions)
open Fillers (between basepoint finish)
variable {n m : ℕ}

def toBased (e : Fin 2 → X.obj 0) :
    Pasting.Map (maps (border e)) (between (e 0) (e 1)) where
  app t := ⟨⟨(),t.val,((t.property (Cylinder.const 0 _) (Arrow.ident _)).1 (.inl rfl)).symm⟩,
    (t.property (Cylinder.const 1 _) (Arrow.ident _)).1 (.inr rfl)⟩
  natural _ _ := rfl

theorem along_end (t : (between (e 0) (e 1)).obj n) (i : Fin 2) (u : Arrow m n) :
    t.val.line.app (Cylinder.const i m,u) = X.constant (e i) m := by
  have k : t.val.line.app (Cylinder.const i n,Arrow.ident n) = X.constant (e i) n := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact t.val.eq.symm
    · exact t.property
  exact (t.val.line.natural u (Cylinder.const i n,Arrow.ident n)).trans
    ((congrArg (X.act u) k).trans (X.constant_natural _ _))

def fromBased (e : Fin 2 → X.obj 0) :
    Pasting.Map (between (e 0) (e 1)) (maps (border e)) where
  app t := ⟨t.val.line,by
    intro m a u
    refine ⟨?_,rfl⟩
    rintro (rfl|rfl)
    · exact along_end (e := e) t 0 u
    · exact along_end (e := e) t 1 u⟩
  natural _ _ := rfl

def basedIso (e : Fin 2 → X.obj 0) :
    SimpIso (maps (border e)) (between (e 0) (e 1)) :=
  ⟨toBased e,fromBased e,fun _ => rfl,fun _ => rfl⟩

def basedHomeo (e : Fin 2 → X.obj 0) :
    fixed (X := X) e ≃ₜ space (between (e 0) (e 1)) := homeo (basedIso e)

end
end WeakUnits.Geometry.RelativePaths
