module
public import WeakUnits.MarkedTableSegal
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # The composition span at three specified object names -/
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

namespace MarkedTable
variable {A q} (D : MarkedTable A q)

open Pasting.Translation (Test hold hold_apply hold_path)
open Pasting.Coordinates (joint)
open Rows (band)
variable {x y z : I} {r t : (theta n).Obj}

def triple (x y z : I) : Names I 2 :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else z

def across : Face 1 2 :=
  ⟨(Strings.leg (C := base) base.pt .out).outer,Unital.Extension.Pin.out_inc _⟩

abbrev H (A : ∀ j, Marking (globes n) (P j)) (q : I → I → J) (x y : I) :=
  realize (A (q x y))

abbrev mid (A : ∀ j, Marking (globes n) (P j)) (q : I → I → J) (x y z : I) :=
  realize (flags A q (triple x y z))

def side (s : Names I 2) (u : Face 1 2) :
    Transform (realize (flags A q s)) (H A q (sub s u 0) (sub s u 1)) :=
  (send (D.cut u s)).thenMap (send (oneLink A q (sub s u)))

def fst (x y z : I) : Transform (mid A q x y z) (H A q x y) :=
  D.side (triple x y z) (unitStep (0 : Fin 2))
def snd (x y z : I) : Transform (mid A q x y z) (H A q y z) :=
  D.side (triple x y z) (unitStep (1 : Fin 2))
def out (x y z : I) : Transform (mid A q x y z) (H A q x z) :=
  D.side (triple x y z) across

def twoFactors (s : Names I 2) (t : (theta n).Obj) :
    SimpIso ((fullProd (fun j => realize (A (entry q s j)))).obj t)
      (times ((H A q (s 0) (s 1)).obj t) ((H A q (s 1) (s 2)).obj t)) where
  to := ⟨fun t => (t 0,t 1),fun _ _ => rfl⟩
  inv := ⟨fun x i => by
      match i with
      | ⟨0,_⟩ => exact x.1
      | ⟨1,_⟩ => exact x.2,
    fun _ _ => funext (pair_cases rfl rfl)⟩
  left _ := funext (pair_cases rfl rfl)
  right _ := rfl

theorem binary (h : ProductCompatible A) (x y z : I) (t : (theta n).Obj) :
    HEquiv (joint ((D.fst x y z).val t) ((D.snd x y z).val t)) := by
  let s := triple x y z
  have k := (matched_equiv A q h s t).comp (HEquiv.of_iso (twoFactors (A := A) (q := q) s t))
  rw [← D.match_spine] at k
  exact k

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
