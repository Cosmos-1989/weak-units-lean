module
public import WeakUnits.InnerIndex

@[expose] public section

/-! # Evaluating the inner right Kan extension at the identity outer map -/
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

abbrev addr {x : C.Obj} {s : D.Obj} (g : C.hom (F.obj s) x) : address F.full x s :=
  ⟨(),g,trivial⟩

abbrev addr₂ {x : C.Obj} {s : D.Obj} (u : Arrow b a) (g : C.hom (F.obj s) x) :
    address (along F).full (a,x) (b,s) :=
  ⟨(),(u,g),trivial⟩

def fetchAt {x} (r : ((rise F Y).obj (a,x)).obj n) :
    ((F.rightObj (lane Y a)).obj x).obj n where
  val s :=
    { app := fun z => (r.val (a,s)).app (addr₂ F a (Arrow.ident a) z.1.2.val,z.2)
      natural := fun u z => (r.val (a,s)).natural u
        (addr₂ F a (Arrow.ident a) z.1.2.val,z.2) }
  natural := by
    rintro s t m g _ ⟨⟨⟨⟩,l,h⟩,v⟩
    exact r.natural (x := (a,s)) (y := (a,t)) (Arrow.ident a,g) trivial
      (addr₂ F a (Arrow.ident a) l,v)

def fetch : Transform (lane (rise F Y) a) (F.rightObj (lane Y a)) where
  val _ :=
    { app := fetchAt F Y a
      natural := fun _ _ => Mor.ext fun _ _ _ => rfl }
  natural := fun _ _ => Mor.ext fun _ _ _ => rfl

theorem fetch_eval :
    ((fetch F Y a).pull F.toFun).thenMap (F.eval (lane Y a)) =
      laneMap ((along F).eval Y) a := rfl

theorem fetch_move (u : Arrow b a) :
    (move (rise F Y) u).thenMap (fetch F Y b) =
      (fetch F Y a).thenMap (F.rightMap (move Y u)) := by
  apply Index.full_unique
  have p := congrArg (fun h => ((fetch F Y a).pull F.toFun).thenMap h)
    (F.eval_natural (move Y u))
  refine Eq.trans ?_ p.symm
  have q := move_natural ((along F).eval Y) u
  change (move (descend F (rise F Y)) u).thenMap _ = _ at q
  rw [move_descend] at q
  exact q

end InnerIndex

end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
