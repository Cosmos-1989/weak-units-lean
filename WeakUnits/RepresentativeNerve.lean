module
public import WeakUnits.NativeSquare
public import WeakUnits.MarkedRepresentative

@[expose] public section

/-! # Comparing the general positive nerve with the selected nerve on each globe -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Native Native.FourNerve

def nativeLevel₄ : Image (last U.model) U.D.good₄ := Image.ground U.D.top
def nativeLevel₃ : Image (third U.model) U.D.good₃ := U.nativeLevel₄.step (by decide)
def nativeLevel₂ : Image (second U.model) U.D.good₂ := U.nativeLevel₃.step (by decide)
def nativeLevel₁ : Image (first U.model) U.D.good₁ := U.nativeLevel₂.step (by decide)
def nativeLevel₀ : Image (all U.model) U.D.good₀ := U.nativeLevel₁.step (by decide)

def forward : Mor (FourNerve.nerve U.model) U.grids.discrete := U.nativeLevel₀.map PUnit.unit
def backward : Mor U.grids.discrete (FourNerve.nerve U.model) := U.nativeLevel₀.inverse PUnit.unit

theorem forward_backward : U.forward.seq U.backward = (FourNerve.nerve U.model).id := U.nativeLevel₀.left _
theorem backward_forward : U.backward.seq U.forward = U.grids.discrete.id := U.nativeLevel₀.right _

theorem forward₁ {a} (v : U.model.one.X a) :
    (U.forward.val Computad.disk₁).app (m := 0) (FourNerve.j₁ U.model v) = U.j₁ v :=
  Subtype.ext ((U.nativeLevel₁.bead (M := U.D.select₀) _).trans (congrArg Subtype.val (U.nativeLevel₂.point (M := U.D.select₁) v)))

theorem forward₂ {a} (v : U.model.two.X a) :
    (U.forward.val Computad.disk₂).app (m := 0) (FourNerve.j₂ U.model v) = U.j₂ v :=
  Subtype.ext ((U.nativeLevel₁.bead (M := U.D.select₀) _).trans (congrArg Subtype.val
    ((U.nativeLevel₂.bead (M := U.D.select₁) _).trans (congrArg Subtype.val (U.nativeLevel₃.point (M := U.D.select₂) v)))))

theorem forward₃ {a} (v : U.model.three.X a) :
    (U.forward.val Computad.disk₃).app (m := 0) (FourNerve.j₃ U.model v) = U.j₃ v :=
  Subtype.ext ((U.nativeLevel₁.bead (M := U.D.select₀) _).trans (congrArg Subtype.val
    ((U.nativeLevel₂.bead (M := U.D.select₁) _).trans (congrArg Subtype.val
      ((U.nativeLevel₃.bead (M := U.D.select₂) _).trans (congrArg Subtype.val (U.nativeLevel₄.point (M := U.D.select₃) v)))))))

theorem forward₄ {a} (v : U.model.four.X a) :
    (U.forward.val disk₄).app (m := 0) (FourNerve.j₄ U.model v) = U.j₄ v :=
  Subtype.ext ((U.nativeLevel₁.bead (M := U.D.select₀) _).trans (congrArg Subtype.val
    ((U.nativeLevel₂.bead (M := U.D.select₁) _).trans (congrArg Subtype.val
      ((U.nativeLevel₃.bead (M := U.D.select₂) _).trans (congrArg Subtype.val (U.nativeLevel₄.bead (M := U.D.select₃) (x := (theta 0).pt) v)))))))
end
end Representative
end WeakUnits.Rewriting.Construction
