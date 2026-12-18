module
public import WeakUnits.TableObjects

@[expose] public section

/-! # Identification of an individual summand with an endpoint fibre -/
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

namespace Table
variable (T : Table I C)

variable (p : T.Constant)

def inverse (f : Map K L) (h : ∀ n, Function.Injective (@f.app n))
    (e : ∀ n (t : L.obj n), ∃ x, f.app x = t) : SimpIso K L where
  to := f
  inv :=
    { app t := (e _ t).choose
      natural u t := h _ ((e _ _).choose_spec.trans ((f.natural u _).trans
        (congrArg (L.act u) (e _ t).choose_spec)).symm) }
  left _ := h _ (e _ _).choose_spec
  right t := (e _ t).choose_spec

def tag (z : Names I a) (t : C.Obj) : Map (T.Piece t z) (T.rows.obj (a,t)) :=
  ⟨fun v => ⟨z,v⟩,fun _ _ => rfl⟩

theorem tag_one (z : Names I a) (t : C.Obj) (n) :
    Function.Injective (@(T.tag z t).app n) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem tagged {z : Names I a} (x : (T.rows.obj (a,t)).obj n) (h : x.1 = z) :
    ∃ u, (T.tag z t).app u = x := by
  subst z
  exact ⟨x.2,rfl⟩

def bandAt (z : Names I 1) (t : C.Obj) :
    SimpIso (T.Piece t z) (Rows.band (T.objects p) t (z 0) (z 1)).toSimp :=
  inverse ⟨fun v => ⟨⟨z,v⟩,rfl,rfl⟩,fun _ _ => rfl⟩
    (fun n _ _ e => T.tag_one z t n (congrArg Subtype.val e)) (by
      intro n x
      obtain ⟨u,h⟩ := T.tagged x.val (((T.endpoints p _ _ _ _).mp x.property).trans (recover z))
      exact ⟨u,Subtype.ext h⟩)

theorem act_inner (f : C.hom s t) (z : Names I a) (x : (T.Piece t z).obj n) :
    ((rowAt T.rows a).act f).app ⟨z,x⟩ = ⟨z,((T.val a z).act f).app x⟩ := by
  change (T.actAt (ord.one a) f).app ⟨z,x⟩ = _
  apply congrArg (Sigma.mk z)
  change ((T.val a z).act f).app (((T.pull (ord.one a) z).val t).app x) = _
  rw [T.ident]
  rfl

end Table

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
