module
public import WeakUnits.UnaryAmounts

@[expose] public section

/-! # Fresh unary generators indexed by operation, side, layer and port -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

inductive Adjoin (G : (paths E).Ends → Type) : (paths E).Ends → Type where
  | old {w : (paths E).Ends} (g : G w) : Adjoin G w
  | extra (a : Sigma G) (output : Bool) (d i : Nat) (e : Sigma E) : Adjoin G (loop e)

namespace Adjoin
open Paths
variable (R : Amount G) {w : (paths E).Ends}

def keep : Subst G (Adjoin G) := Subst.rename (fun _ g => old g)

def ink (a : Sigma G) (out : Bool) (d : Nat) : Ink (Adjoin G) :=
  fun i e => extra a out d i e

def Made (g : G w) (x : Tile (Adjoin G)) :=
  Wrap (ink ⟨w,g⟩ false) (ink ⟨w,g⟩ true) (R.inlet ⟨w,g⟩) (R.outlet ⟨w,g⟩) (Tile.symbol (old g)) x

theorem exists_value (g : G w) : ∃ t : (free (paths E).next (Adjoin G)).X w,
    Made R g ⟨w,t⟩ := by
  obtain ⟨⟨s,t⟩,h⟩ := Wrap.exists_tile (ink ⟨w,g⟩ false) (ink ⟨w,g⟩ true)
    (R.inlet ⟨w,g⟩) (R.outlet ⟨w,g⟩) (Tile.symbol (old g))
  obtain rfl : s = w := h.wall
  exact ⟨t,h⟩

def pad : Subst G (Adjoin G) := ⟨fun _ g => (exists_value R g).choose⟩

theorem made (g : G w) : Made R g ((pad R).act (Tile.symbol g)) := (exists_value R g).choose_spec

theorem controlled : Controlled (widths E) (pad R) (R.code (widths E)) := by
  constructor
  · intro w g
    exact Wrap.seamless (made R g) (atomic (old g))
  · intro w g
    exact Wrap.branches (made R g)
  · intro w g
    funext i j r
    apply propext
    rw [reads_gen]
    exact Wrap.code (made R g) (Constant.single _ _) i j r
  exact R.conserves _

end Adjoin

end Ribbon

end
end WeakUnits.Cells.Plane
