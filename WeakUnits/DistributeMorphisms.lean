module
public import WeakUnits.ReducedTransport

@[expose] public section

/-! # Transporting maps through the free extension isomorphism -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Index
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}


variable (F : Index V W) (U : Forms V) (G : Forms W)

variable {F U G}
noncomputable section
namespace ExactForms
variable (h : ExactForms F U G)
include h

def preimage (P : Space W) (s) (a : (((G.lan P).pull F.toFun).obj s).obj n) :
    ((U.lan (P.pull F)).obj s).obj n := ((h.bijective P s n).2 a).choose

theorem send_back (P : Space W) (s) (a : (((G.lan P).pull F.toFun).obj s).obj n) :
    ((distribute F U G P).val s).app (h.preimage P s a) = a :=
  ((h.bijective P s n).2 a).choose_spec

theorem back_send (P : Space W) (s) (a : ((U.lan (P.pull F)).obj s).obj n) :
    h.preimage P s (((distribute F U G P).val s).app a) = a :=
  (h.bijective P s n).1 (h.send_back P s _)

def inverse (P : Space W) : Transform ((G.lan P).pull F.toFun) (U.lan (P.pull F)) where
  val s := {
    app := h.preimage P s
    natural := by
      intro i j u a
      apply (h.bijective P s i).1
      rw [h.send_back,((distribute F U G P).val s).natural,h.send_back]
  }
  natural := by
    intro s t k u a
    apply (h.bijective P s k).1
    change ((distribute F U G P).val s).app (h.preimage P s _) =
      ((distribute F U G P).val s).app (((U.lan (P.pull F)).act u).app (h.preimage P t a))
    rw [h.send_back,(distribute F U G P).natural,h.send_back]

variable {Z : Pre D}

def push (a : Mor (P.pull F) (restrict V Z)) :
    Transform ((G.lan P).pull F.toFun) Z :=
  (h.inverse P).thenMap (U.extend a)

theorem push_back (a : Mor (P.pull F) (restrict V Z)) :
    ((G.eta P).pull F).seq (arrow V (h.push a)) = a := by
  have e : (distribute F U G P).thenMap (h.push a) = U.extend a :=
    Transform.ext fun s _ v => congrArg ((U.extend a).val s).app (h.back_send P s v)
  rw [← distribute_eta (F := F) (U := U)]
  exact (congrArg U.back e).trans (U.back_extend a)

theorem determines {a b : Transform ((G.lan P).pull F.toFun) Z}
    (e : ((G.eta P).pull F).seq (arrow V a) = ((G.eta P).pull F).seq (arrow V b)) :
    a = b := by
  have r : (distribute F U G P).thenMap a = (distribute F U G P).thenMap b := by
    rw [← U.extend_back ((distribute F U G P).thenMap a),
        ← U.extend_back ((distribute F U G P).thenMap b)]
    apply congrArg U.extend
    rw [← distribute_eta (F := F) (U := U)] at e
    exact e
  apply Transform.ext
  intro s k t
  obtain ⟨x,rfl⟩ := (h.bijective P s k).2 t
  exact congrArg (fun l => (l.val s).app x) r

end ExactForms
end


end Index
end Positive
end WeakUnits.Theta
