module
public import WeakUnits.DensityOfRows
public import WeakUnits.ArrowFamilies
public import WeakUnits.DenseLabels

@[expose] public section

/-! # Mapping spaces of the completed diagram over the given object names -/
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

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

open Outer (ob)
open Unital.Extension (atPoint)
open Unital.Extension.Pin
open Outer.Action (atPair hom)
variable {X : Pre (wreath C)}
variable (f : Mor (rectified R) (restrict (Unital.outer C) X))

def named (u : I) : Obj (rectified R) := (root B).inv.app (m := 0) u

theorem name_named (u : I) : name B (named B u) = u := (root B).right (n := 0) u

theorem named_name (u : Obj (rectified R)) : named B (name B u) = u := (root B).left u

def actual (u : I) : (ob X).obj 0 := send f (named B u)

theorem onto (d : DK f) : Outer.DK.Dense (X := X) (actual B f) := by
  intro y
  obtain ⟨x,e⟩ := d.1 y
  exact ⟨name B x,by unfold actual;rw [named_name];exact e⟩

def fromBand (u v : I) (t : C.Obj) :
    SimpIso (band B t u v).toSimp (sourceRoom B (named B u) (named B v) t).toSimp where
  to := ⟨fun x => ⟨x.val,x.property.1.trans (name_named B u).symm,
    x.property.2.trans (name_named B v).symm⟩,fun _ _ => rfl⟩
  inv := ⟨fun x => ⟨x.val,x.property.1.trans (name_named B u),
    x.property.2.trans (name_named B v)⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

def inTarget (u v : I) (t : C.Obj) := atNodes (restrict (Unital.outer C) X) (susp t)
    (fun i => send f (Unital.Extension.Pin.pair (named B u) (named B v) i))

def extract (u v : I) (t : C.Obj) {x y : (ob X).obj 0}
    (l : x = actual B f u) (r : y = actual B f v) :
    SimpIso (inTarget B f u v t).toSimp ((hom X x y).obj t) := by
  subst x y
  exact ⟨⟨fun z => ⟨z.val,congrFun z.property (0 : Fin 2),congrFun z.property (1 : Fin 2)⟩,
    fun _ _ => rfl⟩,⟨fun z => ⟨z.val,funext (pair_cases z.property.1 z.property.2)⟩,
    fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
