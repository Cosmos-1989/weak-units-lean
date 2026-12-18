module
public import WeakUnits.SiteDensity

@[expose] public section

/-! # The intrinsic pure site and derived rectangular density on it -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace PureSite
noncomputable section
open Rect Disks
open Pasting (HEquiv KanObject)

def region (n) : Subsite (site n) := ⟨Pure n,pure_globe n _ (point n)⟩

abbrev cat (n) := (region n).cat
abbrev arrows (n) := (region n).arrows

def incl (n) : Index (arrows n) (site n) := (region n).root
def rectangles (n) : Index (axes n) (arrows n) :=
  (region n).narrow (rho n) (pure n)

theorem factors (n) : (rectangles n).seq (incl n) = rho n := rfl

/-- Compute the outer and iterated suspended lifting tests using only
pure values. The auxiliary extension assigns compatible families to all
other shapes. Evaluation and assembly are inverse on the pure ones. -/
def Spinal (P : Space (arrows n)) :=
  SpinalPure n (Ran.ground (Subsite.extend P))

theorem density {P : Space (arrows n)} (h : Spinal P) :
    Mor.Weak (Ran.unit (rectangles n) P) :=
  (region n).intrinsic (rho n) (pure n) P (Ran.density_pure n h)

theorem from_full {T : Pre (theta n)} (h : SegalFibrant (Support.thetaSystem n) T) :
    Mor.Weak (Ran.unit (rectangles n) ((restrict (site n) T).pull (incl n))) :=
  (region n).restrict_dense _ _ (fun x _ => Ran.density n h x)

theorem mapping (P : Space (arrows n)) {Q : Space (arrows n)}
    (h : Spinal Q) (k : ∀ x, KanObject (Q.obj x)) :
    HEquiv (Ran.res (rectangles n) P Q) :=
  Ran.res_equiv _ P (density h) k

theorem full_mapping (P : Space (arrows n)) {T : Pre (theta n)}
    (h : SegalFibrant (Support.thetaSystem n) T) :
    HEquiv (Ran.res (rectangles n) P ((restrict (site n) T).pull (incl n))) :=
  Ran.res_equiv _ P (from_full h) (fun x => object_kan h.injective x.val)

end
end PureSite

end Positive
end WeakUnits.Theta
