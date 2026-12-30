module
public import WeakUnits.StrictPlaneGenerators
public import WeakUnits.PointLabels

@[expose] public section

/-! # The bottom skeleton in the strict realization of a graph -/
namespace WeakUnits.StrictTower.Globes.Planes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Rewriting.Computad
noncomputable section
variable {A B : Two.Obj} {I : Type} {R : Rewriting.Rules}
    {Z : Rewriting.Three R} {D : Rewriting.Computad Z}

variable (D : Rewriting.Computad Z)

theorem vertices_determine {p q : Two.Hom (points D).obj A}
    (h : ∀ i, (cells 2 0).map p (node D i) = (cells 2 0).map q (node D i)) : p = q := by
  let X := points D
  let U := (shapes 2).map p
  let V := (shapes 2).map q
  let u := X.iso.to.seq U
  let v := X.iso.to.seq V
  have f (i : D.graph.Obj) : u.app (x := (theta 2).pt) i = v.app (x := (theta 2).pt) i :=
    (globular 2 0).inj (((globular 2 0).post _ p).trans
      ((h i).trans ((globular 2 0).post _ q).symm))
  have e : u = v := NatMap.ext fun {x} i => (u.natural ((theta 2).last x) i).trans
    ((congrArg ((N (n := 2) A).res _) (f i)).trans (v.natural ((theta 2).last x) i).symm)
  apply (density 2).faithful
  exact NatMap.ext fun s => (congrArg U.app (X.iso.right s)).symm.trans
    ((congrArg (fun k => NatMap.app k (X.iso.inv.app s)) e).trans (congrArg V.app (X.iso.right s)))

theorem free_vertices (b : D.graph.Obj → (cells 2 0).obj A) :
    ∃ p : Two.Hom (points D).obj A, (∀ i, (cells 2 0).map p (node D i) = b i) ∧
      ∀ q : Two.Hom (points D).obj A, (∀ i, (cells 2 0).map q (node D i) = b i) → q = p := by
  let X := points D
  let c : D.graph.Obj → (N (n := 2) A).obj (theta 2).pt := fun i => (globular 2 0).name (b i)
  let u := Site.discretePoints (C := theta 2) (K := N (n := 2) A) c
  obtain ⟨p,e⟩ := (density 2).full (X.iso.inv.seq u)
  have w (i : D.graph.Obj) : (cells 2 0).map p (node D i) = b i := by
    let t := X.iso.to.app (x := (theta 2).pt) i
    have l : ((shapes 2).map p).app (x := (theta 2).pt) t = c i :=
      (congrArg (fun v => NatMap.app v (x := (theta 2).pt) t) e).trans
        ((congrArg u.app (X.iso.left (x := (theta 2).pt) i)).trans
          (Site.discretePoints_at (K := N (n := 2) A) c i))
    exact ((globular 2 0).post t p).symm.trans
      ((congrArg (globular 2 0).read l).trans ((globular 2 0).read_name _))
  exact ⟨p,w,fun q k => vertices_determine D fun i => (k i).trans (w i).symm⟩

end
end WeakUnits.StrictTower.Globes.Planes
