module
public import WeakUnits.IteratedEnd

@[expose] public section

/-! # Currying coherent families over a product of small categories -/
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

theorem shift_mul (E : Bifunctor (product J K))
    (i : J.Hom a x) (j : J.Hom y b) (f : J.Hom x c) (g : J.Hom d y)
    (w : ((inner E c d).obj t u).obj n) :
    ((shift E i j).val t u).app (((shift E f g).val t u).app w) =
      ((shift E (J.mul i f) (J.mul g j)).val t u).app w :=
  (E.comp _ _ _ _ w).trans (same (Prod.ext rfl (K.left _)) (Prod.ext rfl (K.left _)))

theorem move_pair (E : Bifunctor (product J K)) (p : String J n) (q : String K n)
    (v : Arrow m n) (w : (E.atString ((pair p q).res v)).obj k) :
    (E.move (pair p q) v).app w =
      ((shift E (p.front v) (p.rear v)).on q).app
        (((inner E (p.res v).first (p.res v).last).move q v).app w) :=
  by
    symm
    refine (E.comp _ _ _ _ w).trans ?_
    exact same (Prod.ext (J.right _) (K.left _)) (Prod.ext (J.left _) (K.right _))

def row (f : E.hoend.obj k) (p : String J n) (r : Arrow n k) :
    (inner E p.first p.last).hoend.obj n where
  val q u _ := ((shift E (p.front u) (p.rear u)).on q).app
    (f.val (pair (p.res u) q) (u.comp r) trivial)
  natural := by
    intro l m v q u _
    let i := shift E (p.front u) (p.rear u)
    refine ((i.on q).natural v _).symm.trans ?_
    refine (congrArg (i.on q).app (f.natural v (pair (p.res u) q) (u.comp r) trivial)).trans ?_
    refine (congrArg (i.on q).app (move_pair E (p.res u) q v _)).trans ?_
    refine (congrArg (i.on q).app
      ((shift E ((p.res u).front v) ((p.res u).rear v)).comm q v _)).trans ?_
    refine (i.comm q v _).trans (congrArg _ ?_)
    refine (shift_mul E _ _ _ _ _).trans ?_
    exact same (Prod.ext (p.front_mul v u) rfl) (Prod.ext (p.rear_mul v u) rfl)

def curry (E : Bifunctor (product J K)) : Map E.hoend (outer E).hoend where
  app f :=
    { val := fun p u _ => row f p u
      natural := by
        intro m n v p t _
        apply Family.ext
        intro k q u h
        symm
        refine (shift_mul E _ _ _ _ _).trans ?_
        exact same (Prod.ext (p.front_mul u v) rfl) (Prod.ext (p.rear_mul u v) rfl) }
  natural _ _ := rfl

end Fubini
end Bifunctor
end WeakUnits.Bar
