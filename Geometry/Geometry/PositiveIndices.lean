module
public import Geometry.PositiveDiagrams
public import WeakUnits.DerivedRightUnit

@[expose] public section

/-! # Simplicial restriction and transformations on the rectangular and pure sites -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
namespace Sites
variable {C : Theta.Cat} {W : Wide C} {P Q : Positive.Space W}

variable {D : Theta.Cat} {V : Wide D}

def index (L : Index V W) : Pos V ⥤ Pos W where
  obj x := L.obj x
  map f := ⟨L.map f.val,L.keep f.property⟩
  map_id x := Subtype.ext (L.ident x)
  map_comp f g := Subtype.ext (L.comp f.val g.val)

def positiveMap (a : Mor P Q) : positive P ⟶ positive Q where
  app i := Geometry.arrow (a.val i.unop)
  naturality i j f := by
    apply SSet.hom_ext
    intro n
    exact ConcreteCategory.hom_ext _ _ fun s => a.natural f.unop.val f.unop.property s

def positiveSource (F : PositiveDiagram W) (P : Positive.Space W) :
    Mor (readPositive F) P ≃ (F ⟶ positive P) where
  toFun a := {
    app := fun i => (counit _).inv ≫ Geometry.arrow (a.val i.unop)
    naturality := by
      intro i j f
      apply SSet.hom_ext
      intro n
      exact ConcreteCategory.hom_ext _ _ fun s => a.natural f.unop.val f.unop.property s
  }
  invFun u := {
    val := fun x => extract (u.app (op x))
    natural := by
      intro x y n f h s
      exact congrArg (fun a => (extract a).app (m := n) s) (u.naturality (posOp f h))
  }
  left_inv _ := Mor.ext fun _ _ _ => rfl
  right_inv _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem positive_seq {R : Positive.Space W} (a : Mor P Q) (b : Mor Q R) :
    positiveMap (a.seq b) = positiveMap a ≫ positiveMap b := rfl

theorem read_restrict (L : Index V W) (F : PositiveDiagram W) :
    readPositive ((index L).op ⋙ F) = (readPositive F).pull L := rfl

theorem restrict_positive (L : Index V W) (P : Positive.Space W) :
    positive (P.pull L) = (index L).op ⋙ positive P := rfl

end Sites

end
end WeakUnits.Geometry
