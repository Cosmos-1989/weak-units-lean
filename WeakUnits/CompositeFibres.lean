module
public import WeakUnits.ArrowSpans

@[expose] public section

/-! # The space of choices of binary composite is contractible over any parameter -/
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

variable (f : Transform P (hom X a b)) (g : Transform P (hom X b c))

theorem square (A : Boundary (restrict W.step X) Z) (x : C.Obj) (u : Witness f g x n) :
    (A.spine (panel x)).map.app u.shape = (chain A f g x).app u.entry :=
  spine_ext u.left u.right

theorem trivial (h : A.Good S.wreathSystem) (x : C.Obj) :
    TrivialFibration ((base f g).val x) := by
  intro K U V i u v e
  have d : (u.post ((data f g).val x)).post (A.spine (panel x)).map =
      (v.post (chain A f g x)).restr i :=
    Pasting.PartialMap.ext fun t a => (square f g A x _).trans
      (congrArg (chain A f g x).app (Pasting.val_eq e t a))
  obtain ⟨w,l,r⟩ := h.spinal (panel x) i _ _ d
  have eq {m} (t : K.obj m) (a : V.has t) :
      (A.spine (panel x)).map.app (w.val t a) = (chain A f g x).app (v.val t a) :=
    Pasting.val_eq r t a
  refine ⟨⟨fun t a => ⟨v.val t a,w.val t a,?_,?_⟩,
    fun j t a => Witness.ext (v.natural j t a) (w.natural j t a)⟩,
    Pasting.PartialMap.ext fun t a => Witness.ext (Pasting.val_eq e t a).symm (Pasting.val_eq l t a),
    rfl⟩
  · exact congrArg (fun z : (spineAt A x).obj _ => z.item (0 : Fin 2)) (eq t a)
  exact congrArg (fun z : (spineAt A x).obj _ => z.item (1 : Fin 2)) (eq t a)

def Equiv {P Q : Pre C} (k : Transform P Q) := ∀ x, HEquiv (k.val x)

theorem base_equiv (h : A.Good S.wreathSystem) : Equiv (base f g) :=
  fun x => HEquiv.of_trivial (trivial f g h x)

theorem change_equiv (h : A.Good S.wreathSystem) {k : Transform Q P} (e : Equiv k) :
    Equiv (precompose f g k) := fun x =>
  HEquiv.cancel_right (base_equiv f g h x) ((base_equiv _ _ h x).comp (e x))
end Action
end
end Outer

end Positive
end WeakUnits.Theta
