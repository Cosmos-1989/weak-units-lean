module
public import WeakUnits.FibreCriterion
public import WeakUnits.IndexedCoproducts

@[expose] public section

/-! # Spine coordinates for an arbitrary discrete relabelling of a Segal object -/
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

namespace DK
open Action (hom atPair pairFor pair_iff)
open Pasting (HEquiv SimpIso Homotopy Homotopic)
open Unital (outer)
open Unital.Repetition (ground)
variable {X Y T : Pre (wreath C)} (f : Transform X Y) {S : Support C}
    {a b c : (ob X).obj 0}

open Unital.Change (chosen obj forget atV Labels)
open Pasting.Over.Fields (Record)
open Pasting.Families (pi sum)
variable {I : Type} (α : I → (ob X).obj 0) {R : Shape C}

abbrev blocks (R : Shape C) (v : Fin (R.len+1) → I) (i : Fin R.len) :=
  (hom X (α (v i.castSucc)) (α (v i.succ))).obj (R.slot i)

abbrev rows (R : Shape C) := sum (fun v => pi (blocks α R v))

abbrev changed (α : I → (ob X).obj 0) := obj (chosen (X := X) α)

def extract (t : ((changed α).obj R).obj n) (i : Fin R.len) :
    (blocks α R (t.tag 0) i).obj n := by
  have e := (ground X).meeting t.val i
  exact ⟨(X.act (column R i)).app t.val,
    (congrArg Boundary.Pair.left e).trans (t.atTag 0 i.castSucc).symm,
    (congrArg Boundary.Pair.right e).trans (t.atTag 0 i.succ).symm⟩

def decompose (R : Shape C) : Map ((changed α).obj R) (rows α R) where
  app t := ⟨t.tag 0,extract α t⟩
  natural u t := congrArg (Sigma.mk (t.tag 0)) (funext fun i =>
    Subtype.ext ((X.act (column R i)).natural u t.val))

def expand (R : Shape C) : Map (rows α R) ((ground X).spans R).space where
  app t :=
    { key := ⟨(),fun j => (chosen (X := X) α).app (t.1 j),fun _ => rfl⟩
      item := fun i => (t.2 i).val
      fits := fun i => Boundary.Pair.ext (t.2 i).property.1 (t.2 i).property.2 }
  natural u t := Record.ext
    (Record.ext rfl (fun j => (chosen (X := X) α).natural u (t.1 j))) (fun _ => rfl)

theorem spine_eq (t : ((changed α).obj R).obj n) :
    ((ground X).spine R).map.app t.val = (expand α R).app ((decompose α R).app t) :=
  Record.ext (Record.ext rfl (fun j => (t.atTag 0 j).symm)) (fun _ => rfl)

def enter (v : (rows α R).obj n) (t : (X.obj R).obj n)
    (e : ((ground X).spine R).map.app t = (expand α R).app v) :
    ((changed α).obj R).obj n :=
  ⟨t,fun _ => v.1,fun _ j => congrArg (fun w => w.key.item j) e.symm⟩

theorem decompose_enter (v : (rows α R).obj n) (t : (X.obj R).obj n)
    (e : ((ground X).spine R).map.app t = (expand α R).app v) :
    (decompose α R).app (enter α v t e) = v :=
  congrArg (Sigma.mk v.1) (funext fun i => Subtype.ext (congrArg (fun u => u.item i) e))
end DK
end
end Outer

end Positive
end WeakUnits.Theta
