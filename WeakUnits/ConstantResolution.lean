module
public import WeakUnits.TwoDiagonals

@[expose] public section

/-! # Vertical strings give a contractible parameter in every outer degree -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
variable {T : Space.{u} 2} {U : Space.{v} 2} {Z : Space.{w} 1} {W : Space.{z} 1}

open Axis

def floor (d : Axis) (m : Nat) : Hom (block d m) (block d m) :=
  ⟨fun _ => (Delta.drop _).comp (Delta.point 0),fun _ _ _ => rfl⟩

def slide (m) : Hom (cylinder (block ver m)) (block ver m) where
  app x := {
    app i := if (x.1.app i).val = 0 then 0 else x.2.app i
    mono := by
      intro i j h
      have t := x.1.mono i j h
      have v := x.2.mono i j h
      have z : (0 : Fin (m+1)).val = 0 := rfl
      split <;> split <;> omega }
  nat _ _ _ := rfl

theorem contract (m : Nat) : Homotopic (floor ver m) (Hom.id _) :=
  .of_edge (slide m) rfl rfl

def evaluateAt (d : Axis) (Z : Space.{w} 1) (m) : Hom (layer (resolution d Z) m) Z where
  app {p k} x := x.app ((Delta.drop _).comp (Delta.point 0),Op.ident p,Delta.ident k)
  nat i s x := x.nat i s ((Delta.drop _).comp (Delta.point 0),Op.ident _,Delta.ident _)

theorem left (d : Axis) (Z : Space.{w} 1) (m) :
    (Rows.level (insert d Z) m).comp (evaluateAt d Z m) = Hom.id Z :=
  Hom.ext fun x => Z.ident x

theorem right (d : Axis) (Z : Space.{w} 1) (m) :
    (evaluateAt d Z m).comp (Rows.level (insert d Z) m) = pre (floor d m) Z :=
  Hom.ext fun x => Hom.ext fun y =>
    (x.nat y.2.1 y.2.2 ((Delta.drop _).comp (Delta.point 0),Op.ident _,Delta.ident _)).symm

theorem vertical (Z : Space.{w} 1) (m) :
    Invertible (Rows.level (insert ver Z) m) := by
  refine ⟨evaluateAt ver Z m,?_,?_⟩
  · exact (congrArg (Homotopic (Hom.id Z)) (left ver Z m)).mpr (.refl _)
  exact (congrArg (Homotopic (Hom.id (layer (resolution ver Z) m))) (right ver Z m)).mpr
    ((contract m).symm.before Z)

end MG

end
end WeakUnits.Rezk.Kan
