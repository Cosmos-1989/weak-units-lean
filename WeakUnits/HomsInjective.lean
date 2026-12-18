module
public import WeakUnits.VerticalBoundary
public import WeakUnits.ArrowVertices

@[expose] public section

/-! # All hom presheaves in a fixed component family are injectively fibrant -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

def pairFor (A : Boundary (restrict W.step X) Z)
    (h : (domBase A).app a = (domBase A).app b) : A.Pair 0 :=
  ⟨_,a,b,rfl,h.symm⟩

theorem pair_iff (h : (domBase A).app a = (domBase A).app b)
    (t : (X.obj (susp x)).obj n) :
    (A.endpoint x).app t = A.ends.constant (pairFor A h) n ↔ (atPair X a b x).has t :=
  ⟨fun e => ⟨congrArg Boundary.Pair.left e,congrArg Boundary.Pair.right e⟩,
   fun e => Boundary.Pair.ext e.1 e.2⟩

theorem injective (k : A.LiftsOver) (d : A.Good S.wreathSystem)
    (h : (domBase A).app a = (domBase A).app b) :
    InjectiveFibrant (hom X a b) := by
  intro P Q f m n v
  have t : Boundary.FixedOver (X := under X) A.suspended (pairFor A h)
      (v.thenMap (forget a b)) :=
    fun t => (pair_iff h _).mpr ((v.val _).app t).property
  obtain ⟨w,e,l⟩ := k.next d f m n _ _ t
  let p : Transform Q (hom X a b) :=
    { val := fun x => ⟨fun u => ⟨_,(pair_iff h _).mp (e u)⟩,
        fun u t => Subtype.ext ((w.val x).natural u t)⟩
      natural := fun u t => Subtype.ext (w.natural u t) }
  exact ⟨p,Transform.ext fun x _ t => Subtype.ext
    (congrArg (fun q => ((Transform.val q x).app t)) l)⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
