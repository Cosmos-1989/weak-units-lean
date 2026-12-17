module
public import WeakUnits.BasedIso
public import WeakUnits.OrdinarySegal
public import WeakUnits.ComputadNerve

@[expose] public section

/-! # The strict spine theorem for the incidence-sensitive computad nerves -/
namespace WeakUnits.Rewriting
open Interval Theta Theta.Site Theta.Strings
variable {P : Rules} {Z : Three P} {E : Type}

theorem Algebra.ordinary (M : Algebra E) : StrictSegal (Support.thetaSystem 2) M.nerve :=
  nerve_strict M.plane (theta_constant 1) (ordinary_strict M.vertical)

theorem Strict3.inner_strict (M : Strict3 E) :
    StrictSegal (Support.thetaSystem 2) M.inside.nerve :=
  nerve_strict M.inside (theta_constant 1) (ordinary_strict M.direct)

theorem Strict3.strict (M : Strict3 E) : StrictSegal (Support.thetaSystem 3) M.nerve :=
  nerve_strict M.outside (theta_constant 2) M.inner_strict

namespace Computad
variable (C : Computad Z)

theorem strict₂ : StrictSegal (Support.thetaSystem 2) C.nerve₂ :=
  C.low.plane.strict (theta_constant 1) (ordinary_strict (free P).vertical)

theorem strict₃ : StrictSegal (Support.thetaSystem 3) C.nerve₃ :=
  (C.low.space Z).strict (theta_constant 2) (strict Z).inner_strict

noncomputable def presented : PresentationByCategory C.nerve₃ :=
  .succ (C.low.space Z).typed (C.low.space Z).iso.symm
    (.recognize _ ((C.low.space Z).strict_paths (theta_constant 2) (strict Z).inner_strict))

variable {X : Pre (theta 4)} (a : Transform C.nerve₃.const (X.pull (Reduction.top 3).i))
    (f : SegalFibrant (Support.thetaSystem 4) X) (k : (topRim 3).ZeroFibres X)

include f k in
theorem fixedBoundary : AssignedConclusion a := assigned_boundary a C.strict₃ f k

noncomputable def four : PresentationByCategory (assigned a).pi :=
  assignedCategory a C.presented f k

end Computad
end WeakUnits.Rewriting
