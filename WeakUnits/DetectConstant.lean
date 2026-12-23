module
public import WeakUnits.ConstantStrings
public import WeakUnits.CompleteRectangle

@[expose] public section

/-! # A natural family is homotopy constant if its rectangular values are -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

theorem rho_terminal (n : Nat) : (rho n).obj (product n).pt = (theta n).pt := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => block (C := theta n) 0 t) ih

structure Pointing (M : Simp) (X : Pre C) where
  val : ∀ t, Map M (X.obj t)
  natural : ∀ {x y n} (f : C.hom x y) (t : M.obj n), (X.act f).app ((val y).app t) = (val x).app t

def Pointing.next {X : Pre (wreath C)} (p : Pointing M X) : Pointing M (under X) :=
  ⟨fun _ => p.val _,fun f => p.natural (up f)⟩

def Pointing.strings {X : Pre (wreath C)} (p : Pointing M X) (R : Shape C) :
    (StringDiagram.stationary M R.len).Hom (Boundary.graph X R) where
  base := p.val (pt C)
  arrow _ := p.val _
  left _ := p.natural (Strings.source _)
  right _ := p.natural (Strings.target _)

theorem Pointing.detect (p : Pointing M X) (g : Good A (Support.thetaSystem n))
    (l : KanObject M) (k : KanObject K)
    (w : ∀ t, HEquiv (p.val ((rho n).obj t))) : ∀ t, HEquiv (p.val t) := by
  induction n generalizing K with
  | zero =>
    rintro ⟨⟩
    exact w ()
  | succ n ih =>
    have b := ih (X := under (C := theta n) X) (A := suspended (W := site n) A)
      p.next g.next (g.tests.ends_kan k) (fun t => w (1,t))
    intro R
    have p₀ := w (product (n+1)).pt
    rw [rho_terminal] at p₀
    have u := (p.strings (C := theta n) R).equiv l
      (Pasting.KanFibration.domain (g.kan _) k)
      (fun _ => StringDiagram.stationary_kan M)
      (fun _ => g.tests.source _) p₀ (fun _ => b _)
    have e : (p.val R).thenMap (((A.spine R).map).thenMap (A.strings R).to) =
        (StringDiagram.repeatPoint M (Shape.len R)).to.thenMap (p.strings R).map :=
      Map.ext fun z => StringDiagram.Entry.ext (fun _ => p.natural _ z)
        (fun _ => p.natural _ z)
    apply HEquiv.cancel_right ((HEquiv.of_trivial (g.spinal R)).comp (.of_iso (A.strings R)))
    exact (congrArg HEquiv e).mpr ((HEquiv.of_iso (StringDiagram.repeatPoint M (Shape.len R))).comp u)

end
end Rect

end Positive
end WeakUnits.Theta
