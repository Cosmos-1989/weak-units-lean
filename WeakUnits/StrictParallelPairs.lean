module
public import WeakUnits.AssignedPairs
public import WeakUnits.InternalCompositionAxes

@[expose] public section

/-! # Actual parallel three-cells and parallel maps from the strict three-globe -/
namespace WeakUnits.StrictTower.Globes.Boundary
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {B B' : (strict 3).Obj} {A A' : (strict 4).Obj}

theorem rim₃ (e : Bool) : (topRim 2).face e = face 3 2 e := by
  cases e <;> exact Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => point_one rfl))

theorem rim₄ (e : Bool) : (topRim 3).face e = face 4 3 e := by
  cases e <;> exact Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ =>
    Hom.ext rfl (fun _ _ _ _ => point_one rfl)))

structure Ends (B : (strict 3).Obj) where
  cell : Bool → TopCells 3 B
  parallel : ∀ e, side 3 2 e B (cell false) = side 3 2 e B (cell true)

namespace Ends

theorem ext {p q : Ends B} (h : ∀ e, p.cell e = q.cell e) : p = q := by
  cases p
  cases q
  cases funext h
  rfl

theorem read_face (f : (N (n := 3) B).obj (topGlobe 3).obj) (e : Bool) :
    (globular 3 2).read ((N (n := 3) B).res ((topRim 2).face e) f) =
      side 3 2 e B ((globular 3 3).read f) := by
  rw [rim₃]
  exact side_read 3 2 e f

def fromPair (p : TopPair (N (n := 3) B)) : Ends B where
  cell e := (globular 3 3).read (p.side e)
  parallel e := (read_face _ _).symm.trans
    ((congrArg (globular 3 2).read (p.agree _ ((topRim 2).misses e))).trans (read_face _ _))

def pair (p : Ends B) : TopPair (N (n := 3) B) where
  side e := (globular 3 3).name (p.cell e)
  agree {x} u h := by
    obtain ⟨e,g,rfl⟩ := (topRim 2).cover u h
    erw [← (N (n := 3) B).comp,← (N (n := 3) B).comp]
    apply congrArg ((N (n := 3) B).res g)
    apply (globular 3 2).inj
    erw [read_face,read_face,Reading.read_name,Reading.read_name,p.parallel]

theorem from_pair (p : Ends B) : fromPair p.pair = p :=
  ext fun _ => (globular 3 3).read_name _

theorem pair_from (p : TopPair (N (n := 3) B)) : (fromPair p).pair = p :=
  ParallelPair.ext fun _ => (globular 3 3).name_read _

def map (p : Ends B) (f : (strict 3).Hom B B') : Ends B' where
  cell e := (cells 3 3).map f (p.cell e)
  parallel e := by rw [side_map,side_map,p.parallel]

theorem change (p : Ends B) (f : (strict 3).Hom B B') :
    (p.map f).pair = p.pair.map ((shapes 3).map f) :=
  ParallelPair.ext fun _ => (globular 3 3).natural_name _ _

end Ends

end
end WeakUnits.StrictTower.Globes.Boundary
