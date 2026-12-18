module
public import WeakUnits.PinnedBand

@[expose] public section

/-! # Pointwise homotopy equivalence from a band to a globular mapping object -/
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

variable {x y : (ob X).obj 0}
  (l : x = actual B f u) (r : y = actual B f v)

def toHom (l : x = actual B f u) (r : y = actual B f v) (t : C.Obj) :
    Map (band B t u v).toSimp ((hom X x y).obj t) :=
  (fromBand B u v t).to.thenMap ((toRoom B (named B u) (named B v) t).thenMap
    ((onNodes f (susp t) _).thenMap (extract B f u v t l r).to))

theorem toHom_value (t : C.Obj) (z : ((band B t u v).toSimp).obj n) :
    ((toHom B f l r t).app z).val =
      (f.val (susp t)).app (((arrowMap B).val t).app z.val) := by
  subst x y
  rfl

theorem toHom_equiv (h : DK f) (t : C.Obj) : HEquiv (toHom B f l r t) :=
  (HEquiv.of_iso (fromBand B u v t)).comp ((toRoom_equiv B _ _ _).comp
    ((h.2 _ _).comp (HEquiv.of_iso (extract B f u v t l r))))

theorem toHom_natural {s t : C.Obj} (g : C.hom s t)
    {z : ((band B t u v).toSimp).obj n} {w : ((band B s u v).toSimp).obj n}
    (e : w.val = ((rowAt R 1).act g).app z.val) :
    (toHom B f l r s).app w = ((hom X x y).act g).app ((toHom B f l r t).app z) := by
  apply Subtype.ext
  change _ = (X.act (up g)).app ((toHom B f l r t).app z).val
  erw [toHom_value,toHom_value,e,(arrowMap B).natural]
  exact f.natural (up g) (up_mem (W := Wide.all C) trivial) _

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
