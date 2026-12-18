module
public import WeakUnits.TableMapping
public import WeakUnits.RealizedPowers

@[expose] public section

/-! # Positive arrays with strictly functorial interval contraction -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Tables
open Pasting (discrete)
open Row (ord)
open Unital.Ordinal (Vtx atVertex)
open Unital.Extension.Pin (unitStep pair_cases)
variable {I : Type}

open Assembly (prod productMarks fullProd productMap proj gather stable)
open Assembly.Sums (disc)
open Disks (globes)
open Realization (insert realize send Pointwise)
variable {J : Type} {P : J → Space (site n)} (A : ∀ j, Marking (globes n) (P j))
  (q : I → I → J)

def entry (z : Names I a) (j : Fin a) := q (z j.castSucc) (z j.succ)
abbrev links (P : J → Space (site n)) (q : I → I → J) (z : Names I a) :=
  prod (fun j => P (entry q z j))
abbrev flags (z : Names I a) := productMarks (fun j => A (entry q z j))

def oneLink (z : Names I 1) : Marking.Hom (flags A q z) (A (q (z 0) (z 1))) :=
  ⟨proj (fun j => P (entry q z j)) (0 : Fin 1),fun _ _ h => h 0⟩

def diagonal (z : Names I 1) : Marking.Hom (A (q (z 0) (z 1))) (flags A q z) := by
  let r {t : (theta n).Obj} {k : Nat} (x : ((P (q (z 0) (z 1))).obj t).obj k)
      (j : Fin 1) : ((P (entry q z j)).obj t).obj k := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact x
  refine ⟨⟨fun t => ⟨fun x j => r (t := t) x j,?_⟩,?_⟩,?_⟩
  · intro k m u x
    apply funext
    intro j
    have e : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst j
    rfl
  · intro x y m f h w
    apply funext
    intro j
    have e : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst j
    rfl
  · intro i v h j
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h

def position (z : Names I a) (j : Fin a) :
    Marking.Hom (flags A q z) (A (entry q z j)) :=
  ⟨proj _ j,fun _ _ h => h j⟩

structure MarkedTable where
  cut : ∀ {a b} (u : Face a b) (z : Names I b),
    Marking.Hom (flags A q z) (flags A q (sub z u))
  ident : ∀ {a} (z : Names I a), cut (ord.one a) z = Marking.Hom.unit (flags A q z)
  comp : ∀ {a b d} (u : Face a b) (v : Face b d) (z : Names I d),
    (cut v z).seq (cut u (sub z v)) = cut (ord.mul u v) z
  single : ∀ {a} (z : Names I a) (j : Fin a),
    (cut (unitStep j) z).seq (oneLink A q (sub z (unitStep j))) = position A q z j

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
