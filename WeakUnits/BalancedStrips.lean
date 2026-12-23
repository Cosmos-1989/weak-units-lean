module
public import WeakUnits.TileSeed

@[expose] public section

/-! # Balanced comparisons and their horizontal product -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

variable {U V W M N L : Power D e}

/-- Both padding identities are part of the comparison, with the
unitors uniquely specified by cancellation. -/
structure Balanced (U V : Power D e) where
  strip : Strip U.state V.state
  pre : Pasting U.I strip strip (left U.state.p U.state.m strip.cell)
  post : Pasting strip V.I strip (right V.state.p V.state.m strip.cell)

namespace Balanced

abbrev cell (P : Balanced U V) := P.strip.cell
abbrev atPair (P : Balanced U V) (s t : G.Cell) := P.strip.atPair s t

def identity (U : Power D e) : Balanced U U where
  strip := U.I
  pre := by rw [U.lam_self]; exact U.law
  post := by rw [U.rho_self]; exact U.law

def tensor (P : Balanced U V) (Q : Balanced M N) : Balanced (U.mul M) (V.mul N) where
  strip := P.strip.tensor Q.strip
  pre := by
    have k := P.pre.tensor Q.pre
    have r := U.state.unit.lam_h M.state.unit (U.mul M).state.unit.toRegular P.strip.face
      Q.strip.face P.strip.start Q.strip.start
    rw [← r] at k
    exact k
  post := by
    have k := P.post.tensor Q.post
    have r := V.state.unit.rho_h N.state.unit (V.mul N).state.unit.toRegular P.strip.face
      Q.strip.face P.strip.finish Q.strip.finish
    rw [← r] at k
    exact k

theorem ext {P Q : Balanced U V} (h : P.strip = Q.strip) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

theorem hext {P : Balanced U V} {Q : Balanced M N}
    (i : U = M) (j : V = N) (h : HEq P.strip Q.strip) : HEq P Q := by
  cases i
  cases j
  exact heq_of_eq (ext (eq_of_heq h))

theorem tensor_assoc (P : Balanced U V) (Q : Balanced M N) (R : Balanced W L) :
    HEq ((P.tensor Q).tensor R) (P.tensor (Q.tensor R)) :=
  hext (U.assoc _ _) (V.assoc _ _) (P.strip.tensor_assoc Q.strip R.strip)
end Balanced

end
end WeakUnits.Tiles
