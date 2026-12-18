module
public import WeakUnits.LimitProducts
public import WeakUnits.AnchorContraction

@[expose] public section

/-! # Evaluation on the unrepeated cell for diagrams with cartesian repeat blocks -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Bar.Diagram (NatMap product)
open Bar.Diagram.Deform (CartesianAlong)

def base (E : I → Diagram ord) : Diagram (cat I) :=
  product (fun i => entries (E i) i)

variable {E : I → Diagram ord} {D : Diagram (cat I)}

theorem base_kan (c : ∀ i, FreeAnchor (E i)) (j : (cat I).Obj) : KanObject ((base E).obj j) :=
  Pasting.Families.kan fun i => (c i).kan (j i)

theorem contract (c : ∀ i, FreeAnchor (E i)) : HEquiv ((base E).eval (origin I)) :=
  Bar.Diagram.product_eval _ _ (fun i j => (c i).kan (j i))
    (fun i => remove_anchor (E i) i (c i))

theorem evaluation (p : NatMap D (base E)) (c : ∀ i, FreeAnchor (E i))
    (k : ∀ j, KanFibration (p.val j))
    (a : CartesianAlong p (includeAll I)) (b : CartesianAlong p (tip I)) :
    HEquiv (D.eval (origin I)) :=
  Bar.Diagram.Deform.restriction_equiv p _ _ _ k (base_kan c) a b (contract c)

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
