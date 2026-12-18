module
public import WeakUnits.ConstantSections

@[expose] public section

/-! # Testing evaluation on the fibres of a fixed boundary -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

namespace Base
open Pasting.Arc (fibre)
variable (A : Base P Z)

variable {G : Fun J J} (x : J.Obj)
    (a : Change (ident J) G) (b : Change (constant J x) G)
include a b

theorem insert_equiv (k : KanObject Z) : HEquiv (uniform J Z) := by
  have h : HEquiv (identity Z) := ⟨identity _,.refl _,.refl _⟩
  apply HEquiv.cancel_right (Deform.diagram_equiv (fixedBase J Z) x a b
    (fun _ => k) (fun _ => h) (fun _ => h))
  exact HEquiv.transport (.of_eq (Map.ext fun _ => (Z.ident _).symm)) h

theorem forget_equiv (k : KanObject Z) (l : ∀ j, KanFibration (A.proj j)) :
    HEquiv A.underlying := by
  let p := A.projMap.onLimit
  let u := uniform J Z
  have y : KanObject (fixedBase J Z).limit := limit_kan (fun _ => k)
  have v : KanFibration p := A.projMap.kan l
  have h : HEquiv (Fork.first p u) :=
    MappingPath.by_fibres (Fork.last p u) p (g := u) (fun t => t.meet)
      (MappingPath.right_kan v) v k y (insert_equiv x a b k) MappingPath.first_equiv
  exact (HEquiv.of_iso A.asPullback).comp h

theorem eval_by_fibres (k : KanObject Z) (l : ∀ j, KanFibration (A.proj j))
    (e : ∀ z, HEquiv ((A.atPoint z).eval x)) : HEquiv (P.eval x) := by
  have w : ∀ {n} (t : A.limit.space.obj n), (A.proj x).app ((P.eval x).app t.cone) =
      t.value := fun t => (t.constant (String.const x _) (Arrow.ident _)).trans (Z.ident _)
  apply HEquiv.cancel_left (A.forget_equiv x a b k l)
  exact MappingPath.by_fibres A.limit.proj (A.proj x) (f := A.underlying.thenMap (P.eval x))
    (g := identity Z) w (A.kan l) (l x) k k ⟨identity Z,.refl _,.refl _⟩
    (fun z => (HEquiv.of_iso (A.fibreLimit z)).comp (e z))

end Base
end Diagram
end WeakUnits.Bar
