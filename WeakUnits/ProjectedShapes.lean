module
public import WeakUnits.PrincipalReduction
public import WeakUnits.AmbientGlobe

@[expose] public section

/-! # Split epimorphisms and dimension under adjunction of test shapes -/
namespace WeakUnits.Theta
open Site Collapse
noncomputable section
namespace Dimension.Projected
variable {n : Nat} {X : SetPre (theta n)} {x : (theta (n+1)).Obj} {y z : (theta n).Obj}
local notation "R" => Reduction.top n
local notation "J" => Reduction.inclusion n
theorem expand (f : (theta n).hom ((R).r.obj x) y) :
    (R).toHigher (x := x) f = (theta (n+1)).mul ((R).projection x) ((R).i.map f) := by
  rw [← (R).higher ((theta (n+1)).mul _ _),(R).project_left]

theorem split (f : (theta n).hom ((R).r.obj x) y) :
    Split ((R).toHigher (x := x) f) ↔ Split f := by
  constructor
  · rintro ⟨s,e⟩
    have h : (theta n).mul ((R).r.map s) f = (R).counit y := by
      apply Eq.trans _ (congrArg (R).toLower e)
      rw [(R).source,(R).lower]
    refine ⟨(theta n).mul (Reduction.inverse J y) ((R).r.map s),?_⟩
    rw [(theta n).assoc,h,Reduction.counit_left]
  rintro ⟨s,e⟩
  rw [expand]
  refine Collapse.compose (Reduction.projection_split n x) ⟨(R).i.map s,?_⟩
  rw [← (R).i.comp,e,(R).i.ident]

theorem post (f : (theta n).hom ((R).r.obj x) y) (g : (theta n).hom y z) :
    (theta (n+1)).mul ((R).toHigher (x := x) f) ((R).i.map g) =
      (R).toHigher (x := x) ((theta n).mul f g) := by
  rw [← (R).higher ((theta (n+1)).mul _ _),(R).target,(R).lower]

theorem read (f : (theta n).hom ((R).r.obj x) y) (b : X.obj y) :
    (X.pull (R).r).res ((R).toHigher (x := x) f) ((Reduction.restricted J X).to.app b) =
      X.res f b := by
  change X.res _ (X.res ((R).counit y) b) = _
  have w : (theta n).mul ((R).r.map ((R).toHigher (x := x) f)) ((R).counit y) = f := by
    unfold Reduction.counit
    rw [← (R).source,(theta (n+1)).right,(R).lower]
  rw [X.comp,w]

theorem label (b : X.obj y) :
    Nondegenerate (Support.thetaSystem (n+1)) (X.pull (R).r) ((Reduction.restricted J X).to.app b)
      ↔ Nondegenerate (Support.thetaSystem n) X b := by
  refine (pull_nd J (X := X.pull (R).r) (a := y)
    ((Reduction.restricted J X).to.app b)).symm.trans ?_
  constructor
  · intro h
    let e := Reduction.restricted J X
    have v : Nondegenerate (Support.thetaSystem n) X (e.inv.app (e.to.app b)) :=
      Fibre.nd_image e.symm _ h
    rwa [e.left] at v
  exact Fibre.nd_image (Reduction.restricted J X) b

end Dimension.Projected
end
end WeakUnits.Theta
