module
public import Geometry.BicartesianShapes
public import Geometry.ActualBinaryDomain

@[expose] public section

/-! # The same bicartesian square in Θ, its positive subcategory and the pure site -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Theta.Collapse PureSite
variable {n : ℕ}

abbrev common (i : Fin n) : Pos (site n) := Binary.seam i
abbrev globe (n : ℕ) : Pos (site n) := (topGlobe n).obj
abbrev shape (i : Fin n) : Pos (site n) := Binary.shape n i

def rim (i : Fin n) (b : Bool) : common i ⟶ globe n :=
  ⟨Binary.rim n i b,Binary.leg_mem i b⟩

def input (i : Fin n) (j : Fin 2) : globe n ⟶ shape i :=
  ⟨Binary.input n i j,Binary.input_mem i j⟩

theorem theta (i : Fin n) :
    BicartesianSq ((inclusion (site n)).map (rim i true))
      ((inclusion (site n)).map (rim i false))
      ((inclusion (site n)).map (input i 0)) ((inclusion (site n)).map (input i 1)) :=
  ambient (monic n) (Binary.amalgam n i) (Binary.intersection n i)

theorem restricted (i : Fin n) :
    BicartesianSq (rim i true) (rim i false) (input i 0) (input i 1) :=
  positive (monic n) (hereditary n) (Binary.amalgam n i) (Binary.intersection n i)

abbrev joint (i : Fin n) : Pos (arrows n) := Binary.joint i
abbrev summit (n : ℕ) : Pos (arrows n) := Binary.summit n

def leg (i : Fin n) (b : Bool) : joint i ⟶ summit n :=
  ⟨Binary.leg i b,Binary.leg_mem i b⟩

def port (i : Fin n) (j : Fin 2) : summit n ⟶ Inert.shape i :=
  ⟨Binary.sideMap i j,Binary.input_mem i j⟩

theorem pure_square (i : Fin n) :
    BicartesianSq (leg i true) (leg i false) (port i 0) (port i 1) :=
  positive (Binary.pure_monic n) (Binary.pure_hereditary n)
    (Binary.pure_amalgam i) (Binary.pure_intersection i)

end Gluing
end
end WeakUnits.Geometry.Sites
