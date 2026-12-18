module
public import WeakUnits.CartesianChange

@[expose] public section

/-! # Evaluation of a constant coherent diagram on a contracted category -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

variable {S : Diagram J}
open Pasting.Fork (Pair)

namespace Deform
open Pasting.Over (Cartesian)
variable {F G : Fun J J} {x : J.Obj} (f : NatMap P Q)

variable (P : Diagram J) (x : J.Obj)

def insert : Map (P.obj x) (P.reindex (constant J x)).limit where
  app t :=
    { val := fun _ u => (P.obj x).act u t
      natural := fun u _ v => ((P.obj x).comp u v t).trans (P.unit _).symm }
  natural u t := Cone.ext fun _ v => (P.obj x).comp v u t

theorem const_hom (s : Change F G) :
    Homotopic ((P.reindex (constant J x)).restrict F) ((P.reindex (constant J x)).restrict G) :=
  .trans (hom s _) (.of_eq (Map.ext fun _ => Cone.ext fun _ _ => P.unit _))

variable (a : Change (ident J) G) (b : Change (constant J x) G)
include a b

theorem evaluate_const : HEquiv ((P.reindex (constant J x)).eval x) := by
  let D := P.reindex (constant J x)
  have e : (D.eval x).thenMap (insert P x) = D.restrict (constant J x) :=
    Map.ext fun t => Cone.ext fun _ v => ((D.eval x).natural v t).symm
  exact ⟨insert P x,.trans (.of_eq e) (.trans (const_hom P x b) (const_hom P x a).symm),
    .of_eq (Map.ext fun _ => (P.obj x).ident _)⟩

theorem diagram_equiv (k : ∀ j, KanObject (P.obj j))
    (u : ∀ j, HEquiv (P.res (a.val j))) (v : ∀ j, HEquiv (P.res (b.val j))) :
    HEquiv (P.eval x) := by
  have i : HEquiv (P.restrict G) := HEquiv.cancel_right
    ((along a P).equiv (fun _ => k _) (fun _ => k _) u)
    (HEquiv.transport (hom a P) (show HEquiv (identity P.limit) from ⟨identity _,.refl _,.refl _⟩))
  have j : HEquiv (P.restrict (constant J x)) := HEquiv.transport (hom b P).symm
    (i.comp ((along b P).equiv (fun _ => k _) (fun _ => k _) v))
  exact j.comp (evaluate_const P x a b)


end Deform
end Diagram
end WeakUnits.Bar
