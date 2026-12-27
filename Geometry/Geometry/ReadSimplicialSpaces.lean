module
public import Geometry.SimplicialSpaces

@[expose] public section

/-! # Every Mathlib diagram is represented with all its natural transformations -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

variable {A B C : Diagram.{u}}

def read (A : Diagram.{u}) : Space.{u} 1 where
  pt p k := (A.obj (op ⦋p.1⦌)) _⦋k⦌
  res {p q k l} a t x := (A.obj (op ⦋p.1⦌)).map (simplex t).op
    ((A.map (simplex a.1).op).app (op ⦋l⦌) x)
  ident {p k} x := by
    change (A.obj (op ⦋p.1⦌)).map (𝟙 (op ⦋k⦌))
      ((A.map (𝟙 (op ⦋p.1⦌))).app (op ⦋k⦌) x) = x
    rw [A.map_id,CategoryTheory.Functor.map_id]
    rfl
  comp {p q r k l m} a b s t x := by
    have eq := ConcreteCategory.congr_hom ((A.map (simplex a.1).op).naturality (simplex t).op)
      ((A.map (simplex b.1).op).app (op ⦋m⦌) x)
    refine (congrArg ((A.obj (op ⦋p.1⦌)).map (simplex s).op) eq).trans ?_
    change _ = (A.obj (op ⦋p.1⦌)).map ((simplex t).op ≫ (simplex s).op)
      ((A.map ((simplex b.1).op ≫ (simplex a.1).op)).app (op ⦋m⦌) x)
    rw [A.map_comp,CategoryTheory.Functor.map_comp]
    rfl

def readMap (f : A ⟶ B) : Tamsamani.Hom (read A) (read B) where
  app {p k} x := (f.app (op ⦋p.1⦌)).app (op ⦋k⦌) x
  nat {p q k l} a s x := by
    have h := congrArg (fun m => m.app (op ⦋l⦌)) (f.naturality (simplex a.1).op)
    exact (ConcreteCategory.congr_hom ((f.app (op ⦋p.1⦌)).naturality (simplex s).op) _).trans
      (congrArg ((B.obj (op ⦋p.1⦌)).map (simplex s).op)
        (ConcreteCategory.congr_hom h x))

/-- The comparison is the identity on simplices in every bidegree. -/
def unit (X : Space.{u} 1) : Tamsamani.Hom X (read (write X)) :=
  ⟨fun x => x,fun a t x => (joint a t x).symm⟩

def retract (X : Space.{u} 1) : Tamsamani.Hom (read (write X)) X :=
  ⟨fun x => x,fun a t x => joint (X := X) a t x⟩

theorem unit_retract (X : Space.{u} 1) :
    (unit X).comp (retract X) = .id X := rfl

theorem retract_unit (X : Space.{u} 1) :
    (retract X).comp (unit X) = .id _ := rfl

def toDiagram (f : Tamsamani.Hom X (read A)) : write X ⟶ A where
  app a := Large.maps _ _ (level f a.unop.len |>.comp {
    app := fun x => x
    nat := by
      intro p q k l b t x
      change _ = (A.obj a).map (simplex t).op _
      change (A.obj a).map (simplex t).op ((A.map (𝟙 a)).app _ x) = _
      rw [A.map_id]
      rfl })
  naturality a b d := by
    apply SSet.hom_ext
    intro c
    apply ConcreteCategory.hom_ext
    intro x
    have h := f.nat (p := (b.unop.len,())) (q := (a.unop.len,()))
      (delta d.unop,()) (Delta.ident c.unop.len) x
    change _ = (A.obj b).map (𝟙 c) ((A.map (simplex (delta d.unop)).op).app c _) at h
    rw [Large.simplex_delta,Quiver.Hom.op_unop,CategoryTheory.Functor.map_id] at h
    exact h

def adj (X : Space.{u} 1) (A : Diagram.{u}) :
    Tamsamani.Hom X (read A) ≃ (write X ⟶ A) where
  toFun := toDiagram
  invFun f := (unit X).comp (readMap f)
  left_inv _ := Tamsamani.Hom.ext fun _ => rfl
  right_inv _ := hom_ext fun _ _ _ => rfl

end
end WeakUnits.Geometry.Bisimplicial
