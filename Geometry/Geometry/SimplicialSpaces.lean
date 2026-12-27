module
public import Geometry.LargeDiagrams
public import WeakUnits.HorizontalTensor

@[expose] public section

/-! # Simplicial spaces and their two independent restriction operators -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

abbrev Diagram := SimplexCategoryᵒᵖ ⥤ SSet.{u}

def write (X : Space.{u} 1) : Diagram.{u} where
  obj a := Large.nerve (layer X a.unop.len)
  map d := Large.induced (act X (delta d.unop))
  map_id a := by
    apply SSet.hom_ext
    intro b
    exact ConcreteCategory.hom_ext _ _ fun x => X.ident _
  map_comp f g := by
    apply SSet.hom_ext
    intro b
    exact ConcreteCategory.hom_ext _ _ fun x =>
      (Rezk.Kan.Rows.act_comp X (delta g.unop) (delta f.unop) x).symm

def induced (f : Tamsamani.Hom X Y) : write X ⟶ write Y where
  app a := Large.induced (level f a.unop.len)
  naturality a c d := by
    apply SSet.hom_ext
    intro b
    exact ConcreteCategory.hom_ext _ _ fun x =>
      f.nat (p := (c.unop.len,())) (q := (a.unop.len,())) (delta d.unop,()) (Delta.ident b.unop.len) x

theorem joint {p q : Shape 1} {m n : ℕ} (a : Op p q) (t : Delta m n) (x : X.pt q n) :
    ((write X).obj (op ⦋p.1⦌)).map (simplex t).op
      (((write X).map (simplex a.1).op).app (op ⦋n⦌) x) = X.res a t x :=
  X.comp (Op.ident p) a t (Delta.ident n) x

/-- Recover joint naturality directly from naturality separately in the two directions. -/
def back (f : write X ⟶ write Y) : Tamsamani.Hom X Y where
  app {p k} x := (f.app (op ⦋p.1⦌)).app (op ⦋k⦌) x
  nat {p q k l} a t x := by
    refine (congrArg ((f.app (op ⦋p.1⦌)).app (op ⦋k⦌)) (joint a t x).symm).trans ?_
    refine Eq.trans ?_ (joint (X := Y) a t _)
    have h := congrArg (fun m => m.app (op ⦋l⦌)) (f.naturality (simplex a.1).op)
    exact (ConcreteCategory.congr_hom ((f.app (op ⦋p.1⦌)).naturality (simplex t).op) _).trans
      (congrArg (((write Y).obj (op ⦋p.1⦌)).map (simplex t).op)
        (ConcreteCategory.congr_hom h x))

theorem hom_ext {A B : Diagram.{u}} {f g : A ⟶ B}
    (e : ∀ a b x, (f.app a).app b x = (g.app a).app b x) : f = g :=
  NatTrans.ext (funext fun a => SSet.hom_ext fun b =>
    ConcreteCategory.hom_ext _ _ (e a b))

def maps (X Y : Space.{u} 1) : Tamsamani.Hom X Y ≃ (write X ⟶ write Y) where
  toFun := induced
  invFun := back
  left_inv _ := Tamsamani.Hom.ext fun _ => rfl
  right_inv _ := hom_ext fun _ _ _ => rfl

@[simp] theorem induced_id (X : Space.{u} 1) : induced (.id X) = 𝟙 _ := rfl
@[simp] theorem induced_comp (f : Tamsamani.Hom X Y) (g : Tamsamani.Hom Y Z) :
    induced (f.comp g) = induced f ≫ induced g := rfl

end
end WeakUnits.Geometry.Bisimplicial
