module
public import WeakUnits.ObjectDescent
public import WeakUnits.EquivalenceOnFibres
public import WeakUnits.SpineEquivalence
public import WeakUnits.IndexedSpaces

@[expose] public section

/-! # The functor induced on homs uses strict fibres over specified endpoints -/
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

abbrev points : Map (ob X) (ob Y) := f.val (pt C)
abbrev sends (a : (ob X).obj 0) := (points f).app a

def onPair : Map (ground X).ends (ground Y).ends where
  app t := ⟨(),(points f).app t.left,(points f).app t.right,rfl,rfl⟩
  natural u _ := Boundary.Pair.ext (A := ground Y) ((points f).natural u _) ((points f).natural u _)

theorem law (x : C.Obj) (t : (X.obj (susp x)).obj n) :
    ((ground Y).endpoint x).app ((f.val (susp x)).app t) =
      (onPair f).app (((ground X).endpoint x).app t) :=
  Boundary.Pair.ext (A := ground Y) (f.natural _ _).symm (f.natural _ _).symm

abbrev pair (X : Pre (wreath C)) (a b : (ob X).obj 0) :=
  pairFor (ground X) (a := a) (b := b) rfl

def atFibre (a b : (ob X).obj 0) (x : C.Obj) :=
  Pasting.Over.map ((ground X).endpoint x) ((ground Y).endpoint x) (law f x)
    (show (onPair f).app (pair X a b) = pair Y (sends f a) (sends f b) from rfl)

def fibreIso (X : Pre (wreath C)) (a b : (ob X).obj 0) (x : C.Obj) :
    SimpIso ((hom X a b).obj x)
      (Pasting.Arc.fibre ((ground X).endpoint x) (pair X a b)).toSimp where
  to := ⟨fun t => ⟨t.val,(pair_iff (A := ground X) (a := a) (b := b) (x := x) rfl t.val).mpr t.property⟩,
    fun _ _ => Subtype.ext rfl⟩
  inv := ⟨fun t => ⟨t.val,(pair_iff (A := ground X) (a := a) (b := b) (x := x) rfl t.val).mp t.property⟩,
    fun _ _ => Subtype.ext rfl⟩
  left _ := rfl
  right _ := rfl

def onHom (a b : (ob X).obj 0) :
    Transform (hom X a b) (hom Y (sends f a) (sends f b)) where
  val x := ((fibreIso X a b x).to.thenMap (atFibre f a b x)).thenMap (fibreIso Y _ _ x).inv
  natural u t := Subtype.ext (f.natural (up u) t.val)

def Essential := ∀ y : (ob Y).obj 0, ∃ x : (ob X).obj 0, (ob Y).cls (sends f x) = (ob Y).cls y

def FullyFaithful := ∀ (x y : (ob X).obj 0) z, HEquiv ((onHom f x y).val z)

def Test := Essential f ∧ FullyFaithful f
end DK
end
end Outer

end Positive
end WeakUnits.Theta
