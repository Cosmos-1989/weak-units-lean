module
public import WeakUnits.SimplexStringValues

@[expose] public section

/-! # Restriction in the labelling simplex commutes with every string and presheaf operator -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

namespace Diagram
def vertical (A : Diagram C) (u : Arrow l k) (z : Points (objects A) n k) (x : C.Obj) :
    Labels.Edge (cell A ((objects A).act u ∘ z) x) (cell A z x) where
  site := (delta C).unit (n,x)
  op := u
  over := rfl

theorem interchange (A : Diagram C) (v : Arrow m n) (u : Arrow l k) (a : C.hom x y)
    (z : Points (objects A) n k) :
    (A.values.res (along A v a z)).thenMap (A.values.res (vertical A u (z ∘ atV v) x)) =
    (A.values.res (vertical A u z y)).thenMap
      (A.values.res (along A v a ((objects A).act u ∘ z))) := by
  apply Map.ext
  intro d t
  refine (A.values.comp (vertical A u (z ∘ atV v) x) (along A v a z) t).trans ?_
  refine Eq.trans ?_ (A.values.comp (along A v a ((objects A).act u ∘ z)) (vertical A u z y) t).symm
  exact congrArg (fun b : Labels.Edge (cell A ((objects A).act u ∘ z ∘ atV v) x)
    (cell A z y) => (A.values.res b).app t)
    (Labels.Edge.ext (Prod.ext rfl ((C.left a).trans (C.right a).symm)) rfl)

def restrict (A : Diagram C) (u : Arrow l k) :
    Rows.Mor (rows A k) (rows A l) ((objects A).act u) where
  val {n} z :=
    { val := fun x => A.values.res (vertical A u z x)
      natural := fun a t => congrArg (fun f => Map.app f t) (interchange A (Arrow.ident n) u a z) }
  natural v z := Transform.ext fun x _ t => congrArg (fun f => Map.app f t)
    (interchange A v u (C.unit x) z)

theorem restrict_weak (A : Diagram C) (u : Arrow l k) : (restrict A u).Weak :=
  fun {n} z x => A.good.localize (i := (n,x)) z u

theorem restrict_map (f : A.Hom B) (u : Arrow l k) (z : Points (objects A) n k) (x : C.Obj)
    {d} (t : ((value A z).obj x).obj d) :
    ((f.val.val _).app ((A.values.res (vertical A u z x)).app t)) =
      (B.values.res ((Labels.change ((tuples C).map f.base)).map (vertical A u z x))).app
        ((f.val.val (cell A z x)).app t) :=
  f.val.natural (vertical A u z x) t

end Diagram

end
end WeakUnits.Theta.Positive.Rect.Algebra
