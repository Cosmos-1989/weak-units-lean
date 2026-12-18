module
public import WeakUnits.TimeDiagram

@[expose] public section

/-! # Adjunction between the time diagram and the external product -/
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

def curry (p : Transform (product G X) T) : Transform X (obj G T) where
  val _ := {
    app := fun x => {
      val := fun {A} t _ => (p.val A).app (t.1,(X.act t.2).app x)
      natural := fun f t _ => (congrArg (fun y => (p.val _).app (G.res f t.1,y))
        (X.comp f.outer t.2 x).symm).trans (p.natural f (t.1,(X.act t.2).app x)) }
    natural := fun u x => Label.ext fun t _ =>
      (congrArg (fun y => (p.val _).app (t.1,y)) ((X.act t.2).natural u x)).trans
        ((p.val _).natural u (t.1,(X.act t.2).app x)) }
  natural f x := Label.ext fun t _ => congrArg (fun y => (p.val _).app (t.1,y)) (X.comp t.2 f x)

def uncurry (p : Transform X (obj G T)) : Transform (product G X) T where
  val A := ⟨fun t => ((p.val A.len).app t.2).val (t.1,Arrow.ident _) trivial,
    fun u t => Label.at_eq ((p.val A.len).natural u t.2) (t.1,Arrow.ident _) trivial⟩
  natural f t :=
    (Label.at_eq (p.natural f.outer t.2) (G.res f t.1,Arrow.ident _) trivial).trans
      (((p.val _).app t.2).natural f (t.1,Arrow.ident _) trivial)

theorem triangle (p : Transform X (obj G T)) : curry (uncurry p) = p :=
  Transform.ext fun _ _ x => Label.ext fun t _ =>
    Label.at_eq (p.natural t.2 x) (t.1,Arrow.ident _) trivial

theorem reverse (p : Transform (product G X) T) : uncurry (curry p) = p :=
  Transform.ext fun A _ t => congrArg (fun y => (p.val A).app (t.1,y)) (X.ident t.2)

theorem curry_comp (i : Transform X Y) (r : Transform (product G Y) T) :
    i.thenMap (curry r) = curry ((Cartesian.right (constant G) (forgetMap C i)).thenMap r) :=
  Transform.ext fun _ _ x => Label.ext fun t _ =>
    congrArg (fun y => (r.val _).app (t.1,y)) (i.natural t.2 x).symm

theorem injective (a : NatMap G H) (h : ∀ x, Function.Injective (@a.app x))
    (k : InjectiveFibrant T) : Bisimplex.Injective (atBase a T) := by
  intro U V i b d p q e
  have g : Cartesian.Matches (constantMap a) (forgetMap C i) (uncurry q) (uncurry p) :=
    fun A => fun x y => (Label.at_eq (SmallObject.apply_eq e y) (x,Arrow.ident _) trivial).symm
  obtain ⟨r,l,w⟩ := Cartesian.extend (fun x _ => h x) (fun x => b x.len) g k (fun x => d x.len)
  exact ⟨curry r,(curry_comp i r).trans ((congrArg curry w).trans (triangle p)),(congrArg curry l).trans (triangle q)⟩

theorem fibrant (G : SetPre (wreath C)) (k : InjectiveFibrant T) : InjectiveFibrant (obj G T) := by
  intro U V i b d p
  obtain ⟨r,w⟩ := Cartesian.extend_one _ (uncurry p)
    (i := forgetMap C i) (fun x => b x.len) k (fun x => d x.len)
  exact ⟨curry r,(curry_comp i r).trans ((congrArg curry w).trans (triangle p))⟩

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
