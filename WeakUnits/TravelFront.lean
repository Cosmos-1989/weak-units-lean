module
public import WeakUnits.TravelDiagonal
public import WeakUnits.ConstantFibre
public import WeakUnits.PointTransport

@[expose] public section

/-! # Gluing the initial time and the marked vertex paths -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

open Bisimplex (diag diagMap)
open Bisimplex.Constant (initial fixed)
open Transport (side admits)
open Pasting.Fork (Pair)

abbrev front (S : Shape C) (T : Pre (wreath C)) (m : Nat) :=
  Pasting.Fork.obj ((restriction S T).val 0) (initial (lists S T) m)

abbrev frame (S : Shape C) (m : Nat) := border (points S) (side m 0)
abbrev attach (S : Shape C) (m : Nat) := borderCell (point_mono S) (side m 0)

def bottom (x : (front S T m).obj n) :
    Label (strip (represent S) (side m 0)) (T.level n) where
  val t _ := x.fst.val.val (t.1,Arrow.drop _) trivial
  natural f t _ := x.fst.val.natural f (t.1,Arrow.drop _) trivial

theorem low {t : Arrow n m} (h : (side m 0).has t) :
    (Arrow.drop n).comp (Arrow.pick 0) = t := Arrow.ext fun a l => (h a l).symm

theorem fits (x : (front S T m).obj n) :
    (attach S m).Agrees (bottom x) (fun _ => x.snd.val) := by
  rintro A ⟨⟩ t l
  exact (Label.at_eq (congrArg Subtype.val x.meet) (t.1,Arrow.drop _) trivial).trans
    (x.snd.val.congr _ _ (Prod.ext rfl (low l)))

def join (x : (front S T m).obj n) : Label (frame S m) (T.level n) :=
  ((attach S m).pushout _ _ (fits x)).choose

theorem joined (x : (front S T m).obj n) :
    (attach S m).Extends (bottom x) (fun _ => x.snd.val) (join x) :=
  ((attach S m).pushout _ _ (fits x)).choose_spec.1

def gluing (S : Shape C) (T : Pre (wreath C)) (m : Nat) :
    Map (front S T m) (Site.space (frame S m) T) where
  app := join
  natural u x := (((attach S m).pushout _ _ (fits ((front S T m).act u x))).choose_spec.2
    ((Site.space (frame S m) T).act u (join x))
    ⟨Label.ext fun t l => congrArg ((T.obj _).act u) (Label.at_eq (joined x).1 t l),
     fun i t => congrArg ((T.obj _).act u) ((joined x).2 i t)⟩).symm

theorem union_full (x : ((bundle S T).obj m).obj n) :
    x.val.restr (top (frame S m)) = join ((Bisimplex.Constant.relative (restriction S T) m).app x) :=
  ((attach S m).pushout _ _ (fits ((Bisimplex.Constant.relative (restriction S T) m).app x))).choose_spec.2 _
    ⟨Label.ext fun _ h => x.val.congr _ _ (Prod.ext rfl (low h).symm),fun _ _ => rfl⟩

theorem good (x : (front S T m).obj 0) : admits (frame S m) T (join x) := by
  rintro ⟨f,v⟩ g y
  let i : Vtx S.len := ⟨f.outer.first,Nat.succ_le_succ (f.outer.bound _ _)⟩
  have e : (join x).val (f,v) g = x.snd.val.val (x := susp C.pt) (i,v) trivial :=
    ((join x).congr g ((attach S m).land () (i,v)) (Prod.ext (constant_iff f y) rfl)).trans
      ((joined x).2 () (i,v))
  exact (congrArg (Invertible (ground T)) e).mpr ((congrArg (Invertible (ground T))
    ((arr T).ident _)).mp (x.snd.property i v (Arrow.ident 0)))

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
