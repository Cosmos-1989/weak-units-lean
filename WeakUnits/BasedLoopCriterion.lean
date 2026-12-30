module
public import WeakUnits.PointedSections
public import WeakUnits.PathObjectKan

@[expose] public section

/-! # A based nullhomotopy from one loop action -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Pasting.Fillers
open Arc (fibre)
variable {X Y Z : Simp}

/-- The path fibre over the chosen vertex, in each simplicial degree. -/
def basedLoops (z : Z.obj 0) : Simp where
  obj n := {t : (head z).obj n // (fibre (finish z) z).has t}
  act v t := ⟨_,(fibre (finish z) z).stable v t.property⟩
  ident t := Subtype.ext ((head z).ident t.val)
  comp u v t := Subtype.ext ((head z).comp u v t.val)

theorem basedLoops_eq (z : Z.obj 0) : basedLoops z = between z z := rfl

/-- The two endpoint tests are the cylinder lifting criterion for fibrancy.
The homotopy fixes the chosen vertex, including all its degeneracies. -/
theorem based_null_iff (f : Map X Z) (x : X.obj 0) (h : ∀ t, X.cls x = X.cls t)
    (k : ∀ i, TrivialFibration (PathObject.ev Z i)) (z : Truncated (basedLoops (f.app x))) :
    (∃ H : Homotopy ((terminate X).thenMap (basepoint (f.app x))) f,
      ∀ (n : Nat) (u : Arrow n 1), H.run (X.constant x n) u = Z.constant (f.app x) n)
    ↔ NullLoops f x := by
  have K : KanObject Z := PathObject.of_lifts k
  constructor
  · rintro ⟨H,_⟩
    exact (null_iff_loops f x h K z).mp (Homotopic.step H).symm
  intro v
  let y := f.app x
  let p := Fork.last (finish y) f
  let u := resting f x
  have r : KanFibration p := MappingPath.right_kan (finish_kan K y)
  have d : Truncated (fibre p (p.app u)).toSimp :=
    Truncated.pull (Over.kan p r x) (MappingPath.first_equiv x) z
  let a : (component u).toSimp.obj 0 := ⟨u,((obstruction f y).quotient_zero u).symm⟩
  obtain ⟨s,e,b⟩ := pointed_section (FixedByLoops.trivial v r h d) a
  exact pointed_tracks (s.thenMap (component u).incl) e (congrArg (component u).incl.app b)

end WeakUnits.Bar.Diagram.Base
