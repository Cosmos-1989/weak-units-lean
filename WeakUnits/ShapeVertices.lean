module
public import WeakUnits.ObjectPullback
public import WeakUnits.RelativeFibreTest
public import WeakUnits.IndexedSpaces
public import WeakUnits.SpineEquivalence

@[expose] public section

/-! # The fibration at the ordered vertices of a wreath shape -/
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

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

open Pasting (PartialMap SimpIso)
open Pasting.Arc (fibre)
open Pasting.Families (pi)
open Repetition (ground)
open Bar.Diagram.NatMap (kan_seq)
variable {f : Transform X Y} {B₀ : Support C}

abbrev corners (X : Pre (wreath C)) (S : Shape C) := pi (fun _ : Vtx S.len => ob X)

def tips (X : Pre (wreath C)) (S : Shape C) : Map (X.obj S) (corners X S) where
  app x i := (atV X S i).app x
  natural u x := funext fun i => (atV X S i).natural u x

def atTips (f : Transform X Y) (S : Shape C) : Map (corners X S) (corners Y S) :=
  Pasting.Families.map (fun _ => f.val (pt C))

theorem match_tips (f : Transform X Y) (S : Shape C) (t : (X.obj S).obj n) :
    (tips Y S).app ((f.val S).app t) = (atTips f S).app ((tips X S).app t) :=
  funext fun _ => (f.natural _ t).symm

abbrev withTips (X : Pre (wreath C)) (S : Shape C) (z : (corners X S).obj 0) :=
  (fibre (tips X S) z).toSimp

def alongTips (f : Transform X Y) (S : Shape C) (z : (corners X S).obj 0) :
    Map (withTips X S z) (withTips Y S ((atTips f S).app z)) :=
  Pasting.Over.map (tips X S) (tips Y S) (match_tips f S) rfl

def FixedEquiv (f : Transform X Y) :=
  ∀ S z, HEquiv (alongTips f S z)

theorem FixedEquiv.seq {g : Transform Y T} (a : FixedEquiv f) (b : FixedEquiv g) :
    FixedEquiv (f.thenMap g) :=
  fun _ _ => (a _ _).comp (b _ _)

def keyIso (X : Pre (wreath C)) (S : Shape C) :
    SimpIso ((ground X).key S.len).space (corners X S) where
  to := ⟨fun x => x.item,fun _ _ => rfl⟩
  inv := ⟨fun x => ⟨(),x,fun _ => rfl⟩,fun _ _ => rfl⟩
  left _ := Pasting.Over.Fields.Record.ext rfl (fun _ => rfl)
  right _ := rfl

theorem inj_vertices (k : InjectiveFibrant X) (L : Support C) (S : Shape C) :
    KanFibration (vertices X S) := by
  let A := ground X
  have b := Boundary.tests k L.wreathSystem (outer C)
  have u : KanFibration (Pasting.Over.Fields.product (A.adjacent S.len)
      (fun i => A.suspended.level (S.slot i))).proj :=
    Pasting.Over.Fields.kan _ fun _ => b.next.kan _
  intro K U V i
  exact kan_seq (b.spine_fibration S) u i

theorem tips_kan (k : InjectiveFibrant X) (L : Support C) (S : Shape C) :
    KanFibration (tips X S) := by
  have a : TrivialFibration (keyIso X S).to := TrivialFibration.of_bijective
    (fun _ x y e => ((keyIso X S).left x).symm.trans ((congrArg (keyIso X S).inv.app e).trans ((keyIso X S).left y)))
    (fun _ t => ⟨(keyIso X S).inv.app t,rfl⟩)
  intro K U V i
  exact kan_seq (inj_vertices k L S) a.kan i

end Change

end
end Unital

end Positive
end WeakUnits.Theta
