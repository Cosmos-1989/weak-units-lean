module
public import WeakUnits.EnrichedMapping
public import WeakUnits.PositiveExtension

@[expose] public section

/-! # Left Kan adjunction as a strict isomorphism of simplicial mapping spaces -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

open Pasting (Simp Map)
variable (P : Space W) {Q R : Space W} {T : Pre C}

variable {P} {L : Simp}

noncomputable def param (p : Mor (P.tensor L) (restrict W T)) :
    Transform ((F.lan P).tensor L) T where
  val x :=
    { app := fun t => (T.act t.1.index).app ((p.val t.1.target).app (t.1.val,t.2))
      natural := fun u t => (congrArg (T.act t.1.index).app
        ((p.val t.1.target).natural u (t.1.val,t.2))).trans ((T.act t.1.index).natural u _) }
  natural := by
    intro x y n f t
    let g := C.mul f t.1.index
    have h := p.natural (F.leg g) (F.allowed g) (n := n) (t.1.val,t.2)
    exact (congrArg (T.act (F.head g)).app h).trans
      ((T.comp _ _ _).trans ((congrArg (fun u => (T.act u).app
        ((p.val t.1.target).app (t.1.val,t.2))) (F.factor g)).trans (T.comp _ _ _).symm))

theorem param_place (p : Mor (P.tensor L) (restrict W T)) (f : C.hom x y)
    (t : (P.obj y).obj n) (s : L.obj n) :
    ((F.param p).val x).app (m := n) (F.place P f t,s) =
      (T.act f).app ((p.val y).app (m := n) (t,s)) :=
  (congrArg (T.act (F.head f)).app (p.natural _ (F.allowed f) (t,s))).trans
    ((T.comp _ _ _).trans (congrArg (fun u => (T.act u).app ((p.val y).app (t,s))) (F.factor f)))

noncomputable def enriched (P : Space W) (T : Pre C) :
    Pasting.SimpIso ((F.lan P).maps T) (P.maps (restrict W T)) where
  to := (restriction W _ _).thenMap ((F.eta P).into _)
  inv := ⟨fun p => F.param p,fun _ _ => rfl⟩
  left := by
    intro n p
    apply Transform.ext
    rintro x m ⟨⟨y,f,h,t⟩,s⟩
    have g : (((F.lan P).tensor (Pasting.simplex n)).act f).app
        (m := m) (((F.eta P).val y).app t,s) = (Entry.mk y f h t,s) :=
      Prod.ext ((F.counit P f t).trans (F.place_reduced P h t)) rfl
    exact (p.natural f (n := m) (((F.eta P).val y).app t,s)).symm.trans (congrArg (p.val x).app g)
  right := by
    intro n p
    exact Mor.ext fun x _ t => (F.param_place p (C.unit x) t.1 t.2).trans (T.ident _)

end Forms
end Positive
end WeakUnits.Theta
