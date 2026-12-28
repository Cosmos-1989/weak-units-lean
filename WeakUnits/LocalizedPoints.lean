module
public import WeakUnits.ChainSegments
public import WeakUnits.TamsamaniZero

@[expose] public section

/-! # An ordinary morphism as a constant simplex of its localized mapping space -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative)
open Tamsamani Transfer
open Classical
noncomputable section
variable {A : Relative.{1,0}} {I : Type} {U : I → A.Obj} {m k l : Nat}

def ordinaryPoints (A : Relative.{1,0}) (x y : A.Obj) :
    Hom (Tamsamani.Zero.pointwise (A.Hom x y))
      (fixedHom (ordinary A) (objectChain A x) (objectChain A y)) where
  app f := ⟨segment (A := A) f,by
    intro i
    rcases two i with rfl|rfl <;> rfl⟩
  nat _ _ _ := rfl

def localizedPoints (h : Ids A) (x y : A.Obj) :
    Hom (Tamsamani.Zero.pointwise (A.Hom x y)) (maps h x y) :=
  (ordinaryPoints A x y).comp (onArrows (localize h) (objectChain A x) (objectChain A y))

theorem value_at (h : Ids A) {x y : A.Obj} (f : A.Hom x y) :
    ((localizedPoints h x y).app (p := ()) (k := k) f).val =
      (localize h).app (p := edge) (k := k) (segment (A := A) f) := rfl

theorem chain_at_zero (x : Chain A 0) : objectChain A (x.point 0) = x := by
  refine chain_ext (funext fun i => ?_) ?_
  · have r : i = 0 := by omega
    rw [r]
    rfl
  intro i j h
  have r : i = 0 := by omega
  have s : j = 0 := by omega
  subst i j
  exact heq_of_eq (x.unit 0).symm

end
end WeakUnits.Rezk.Kan.MG
