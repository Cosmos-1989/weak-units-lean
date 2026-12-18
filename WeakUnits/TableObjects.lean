module
public import WeakUnits.VertexTables

@[expose] public section

/-! # The discrete object row and its fibres -/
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

def Constant := ∀ z : Names I 0, ∀ t, SimpIso (T.Piece t z) (discrete Unit)
variable (p : T.Constant)

theorem unique (p : T.Constant) (t : C.Obj) (u v : (T.rows.obj (0,t)).obj n)
    (e : u.1 0 = v.1 0) : u = v := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  change i 0 = j 0 at e
  have h : i = j := funext fun k =>
    (congrArg i (Subsingleton.elim (α := Fin 1) k 0)).trans (e.trans (congrArg j (Subsingleton.elim (α := Fin 1) 0 k)))
  subst j
  exact congrArg (Sigma.mk i) ((p i t).one n (Subsingleton.elim (α := Unit) _ _))

def objects : Objects T.rows (discrete I) where
  iso t :=
    { to := ⟨fun z => z.1 0,fun _ _ => rfl⟩
      inv := ⟨fun i => ⟨fun _ => i,(p (fun _ => i) t).inv.app ()⟩,fun u i =>
        congrArg (Sigma.mk (fun _ : Fin 1 => i)) ((p _ t).inv.natural u ())⟩
      left z := T.unique p t _ z rfl
      right _ := rfl }
  comm _ _ := rfl

theorem atPoint (z : (T.rows.obj (a,t)).obj n) (i : Fin (a+1)) :
    ((T.objects p).iso t).to.app ((vread T.rows t i).app z) = z.1 i := rfl

def two (u v : I) : Names I 1 := fun i => if i.val = 0 then u else v

theorem recover (z : Names I 1) : two (z 0) (z 1) = z :=
  funext (pair_cases rfl rfl)

theorem endpoints (u v : I) (t : C.Obj) (z : (T.rows.obj (1,t)).obj n) :
    (Rows.band (T.objects p) t u v).has z ↔ z.1 = two u v := by
  constructor
  · rintro ⟨h,k⟩
    change z.1 0 = u at h
    change z.1 1 = v at k
    subst u v
    exact (recover z.1).symm
  intro e
  exact ⟨congrFun e 0,congrFun e 1⟩

end Table

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
