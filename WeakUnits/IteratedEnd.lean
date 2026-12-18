module
public import WeakUnits.ProductStrings

@[expose] public section

/-! # The inner bifunctors and the outer diagram of their homotopy ends -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

namespace Fubini

variable {a b c d x y : J.Obj} {t u v z : K.Obj} {E F G : Bifunctor (product J K)}

theorem same {a b x y : (product J K).Obj} {i i' : (product J K).Hom a x}
    {j j' : (product J K).Hom y b} {w : (E.obj x y).obj n}
    (h : i = i') (l : j = j') : (E.res i j).app w = (E.res i' j').app w := by
  rw [h,l]

def inner (E : Bifunctor (product J K)) (a b : J.Obj) : Bifunctor K where
  obj i j := E.obj (a,i) (b,j)
  res f g := E.res (J.one a,f) (J.one b,g)
  unit t := E.unit t
  comp f g h i t := by
    refine (E.comp _ _ _ _ t).trans ?_
    exact same (Prod.ext (J.left _) rfl) (Prod.ext (J.left _) rfl)

def shift (E : Bifunctor (product J K)) (i : J.Hom a x) (j : J.Hom y b) :
    NatMap (inner E x y) (inner E a b) where
  val r s := E.res (i,K.one r) (j,K.one s)
  natural := by
    intro r s h l n u v t
    refine (E.comp _ _ _ _ t).trans (Eq.trans ?_ (E.comp _ _ _ _ t).symm)
    exact same (Prod.ext ((J.right i).trans (J.left i).symm) ((K.left u).trans (K.right u).symm))
      (Prod.ext ((J.left j).trans (J.right j).symm) ((K.right v).trans (K.left v).symm))

def outer (E : Bifunctor (product J K)) : Bifunctor J where
  obj a b := (inner E a b).hoend
  res i j := (shift E i j).induce
  unit t := Family.ext fun _ _ _ => E.unit _
  comp i j f g t := by
    apply Family.ext
    intro n p v h
    refine (E.comp _ _ _ _ (t.val p v h)).trans ?_
    exact same (Prod.ext rfl (K.left _)) (Prod.ext rfl (K.left _))

end Fubini
end Bifunctor
end WeakUnits.Bar
