module
public import WeakUnits.PullInner

@[expose] public section

/-! # The inner extension is computed independently in every row -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

namespace Full


namespace InnerIndex
open Ran
variable {Y Z : Pre (delta D)} {B E : Pre (delta C)}
variable (F : Index V W)

open Ran.Strict (address probe)
variable (Y : Pre (delta D)) (a : Nat)

def returnAt (x) (r : ((F.rightObj (lane Y a)).obj x).obj n) :
    ((rise F Y).obj (a,x)).obj n where
  val s :=
    { app := fun z => ((move Y z.1.2.val.1).val s.2).app
        ((r.val s.2).app (addr F z.1.2.val.2,z.2))
      natural := fun u z => (congrArg ((move Y z.1.2.val.1).val s.2).app
        ((r.val s.2).natural u (addr F z.1.2.val.2,z.2))).trans
          (((move Y z.1.2.val.1).val s.2).natural u _) }
  natural := by
    rintro ⟨i,s⟩ ⟨j,t⟩ m ⟨u,g⟩ _ ⟨⟨⟨⟩,⟨v,l⟩,h⟩,w⟩
    have e := r.natural g trivial (addr F l,w)
    let q := (r.val t).app (addr F l,w)
    refine (congrArg ((move Y (u.comp v)).val s).app e).trans ?_
    refine (Y.comp (x := (i,s)) (y := (a,s)) (z := (a,t))
      (u.comp v,D.unit s) (Arrow.ident a,g) q).trans ?_
    refine Eq.trans ?_ (Y.comp (x := (i,s)) (y := (j,t)) (z := (a,t)) (u,g) (v,D.unit t) q).symm
    exact congrArg (fun f => (Y.act (x := (i,s)) (y := (a,t)) f).app q)
      (Prod.ext rfl ((D.left g).trans (D.right g).symm))

def supply : Transform (F.rightObj (lane Y a)) (lane (rise F Y) a) where
  val x :=
    { app := returnAt F Y a x
      natural := fun _ _ => Mor.ext fun _ _ _ => rfl }
  natural := fun _ _ => Mor.ext fun _ _ _ => rfl

theorem supply_fetch : (supply F Y a).thenMap (fetch F Y a) =
    Transform.id (F.rightObj (lane Y a)) :=
  Transform.ext fun _ _ _ => Mor.ext fun s _ _ => Y.ident (x := (a,s)) _

theorem fetch_supply : (fetch F Y a).thenMap (supply F Y a) =
    Transform.id (lane (rise F Y) a) := by
  apply Transform.ext
  intro x n z
  apply Mor.ext
  rintro ⟨i,s⟩ m ⟨⟨⟨⟩,⟨u,g⟩,h⟩,w⟩
  have e := z.natural (x := (i,s)) (y := (a,s)) (u,D.unit s) trivial
    (addr₂ F a (Arrow.ident a) g,w)
  refine e.symm.trans ?_
  exact congrArg (fun r : address (along F).full (a,x) (i,s) => (z.val (i,s)).app (m := m) (r,w))
    (Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext rfl
      ((congrArg (fun f => C.mul f g) (F.ident s)).trans (C.left g))))))

def rowIso (x) : SimpIso ((lane (rise F Y) a).obj x) ((F.rightObj (lane Y a)).obj x) where
  to := (fetch F Y a).val x
  inv := (supply F Y a).val x
  left z := congrArg (fun p => (Transform.val p x).app z) (fetch_supply F Y a)
  right z := congrArg (fun p => (Transform.val p x).app z) (supply_fetch F Y a)

end InnerIndex

end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
