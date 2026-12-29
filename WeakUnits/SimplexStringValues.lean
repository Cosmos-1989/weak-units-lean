module
public import WeakUnits.StringValues

@[expose] public section

/-! # The inner presheaf over each simplex of each object string space -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

namespace Diagram

abbrev objects (A : Diagram C) : Simp := A.parameter.val

def cell (A : Diagram C) (z : Points (objects A) n k) (x : C.Obj) :
    Labels.Cell ((tuples C).obj A.parameter) :=
  ⟨(n,x),k,z⟩

def along (A : Diagram C) (u : Arrow m n) (a : C.hom x y) (z : Points (objects A) n k) :
    Labels.Edge (cell A (z ∘ atV u) x) (cell A z y) where
  site := (u,a)
  op := Arrow.ident k
  over := funext fun _ => (objects A).ident _

def value (A : Diagram C) (z : Points (objects A) n k) : Pre C where
  obj x := A.values.obj (cell A z x)
  act a := A.values.res (along A (Arrow.ident n) a z)
  ident {x _} t := A.values.unit (a := cell A z x) t
  comp a b t := A.values.comp (along A (Arrow.ident n) a z)
    (along A (Arrow.ident n) b z) t

def move (A : Diagram C) (u : Arrow m n) (z : Points (objects A) n k) :
    Transform (value A z) (value A (z ∘ atV u)) where
  val x := A.values.res (along A u (C.unit x) z)
  natural {x y _} a t := by
    refine (A.values.comp (along A u (C.unit x) z) (along A (Arrow.ident n) a z) t).trans ?_
    refine Eq.trans ?_ (A.values.comp (along A (Arrow.ident m) a (z ∘ atV u))
      (along A u (C.unit y) z) t).symm
    exact congrArg (fun b : Labels.Edge (cell A (z ∘ atV u) x) (cell A z y) =>
      (A.values.res b).app t) (Labels.Edge.ext (Prod.ext rfl ((C.left a).trans (C.right a).symm)) rfl)

def rows (A : Diagram C) (k : Nat) : Rows C ((objects A).obj k) where
  obj := value A
  kan _ _ := A.good.kan _
  res := move A
  ident z := Transform.ext fun x _ t => A.values.unit (a := cell A z x) t
  comp u v z := by
    apply Transform.ext
    intro x l t
    refine (A.values.comp (along A u (C.unit x) (z ∘ atV v))
      (along A v (C.unit x) z) t).trans ?_
    exact congrArg (fun b : Labels.Edge (cell A (z ∘ atV (u.comp v)) x) (cell A z x) =>
      (A.values.res b).app t) (Labels.Edge.ext (Prod.ext rfl (C.left _)) rfl)

def induced (f : A.Hom B) (k : Nat) :
    Rows.Mor (rows A k) (rows B k) (Map.app (m := k) f.base) where
  val {n} z :=
    { val := fun x => f.val.val (cell A z x)
      natural := fun a t => f.val.natural (along A (Arrow.ident n) a z) t }
  natural u z := Transform.ext fun x _ t => f.val.natural (along A u (C.unit x) z) t

theorem weak_iff (f : A.Hom B) :
    Labels.System.Weak f ↔ HEquiv f.base ∧ ∀ k, (induced f k).Weak := by
  constructor
  · exact fun h => ⟨h.1,fun _ {_} z x => h.2 (cell A z x)⟩
  · rintro ⟨h,d⟩
    refine ⟨h,?_⟩
    rintro ⟨⟨n,x⟩,k,z⟩
    exact d k z x

end Diagram

end
end WeakUnits.Theta.Positive.Rect.Algebra
