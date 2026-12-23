module
public import WeakUnits.BandReconstruction

@[expose] public section

/-! # Vertical subproducts of a single column of a pure two-diagram -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}
abbrev last (G : U.Ends → Type) := constant (free U.next G) (site 0)
abbrev vertical (G : U.Ends → Type) := grow (by decide) (last G)
abbrev Strip (G : U.Ends → Type) (X : (theta 1).Obj) := At (last G) X

abbrev boxes (s : Strip G X) (j : Fin (Shape.len X)) : Tile G := row s j

def selected (X : (theta 1).Obj) (l u : Nat) : Native.String.Pick (site 0) X () l u :=
  fun _ _ _ => ⟨(),trivial⟩

def portion (s : Strip G X) (p : l < u) (q : u ≤ Shape.len X) : Tile G :=
  ⟨_,s.val.read (by decide) l u p q (selected X l u)⟩

theorem portion_one (s : Strip G X) (q : l+1 ≤ Shape.len X) :
    portion s (Nat.lt_succ_self l) q = boxes s ⟨l,q⟩ :=
  congrArg (Piece.mk _ (A := free U.next G)) (s.val.singleton (by decide) q (selected X l (l+1)))

theorem portion_split (s : Strip G X) (h : l < m) (k : m < u) (w : u ≤ Shape.len X) :
    Vt (portion s h (Nat.le_trans (Nat.le_of_lt k) w)) (portion s k w)
      (portion s (Nat.lt_trans h k) w) := by
  unfold portion
  have e := s.val.split (by decide) h k w (selected X l u)
  rw [← e]
  exact .join (high (by decide) _ _ _) _ _

theorem portion_last (s : Strip G X) (p : l < u) (w : u+1 ≤ Shape.len X) :
    Vt (portion s p (Nat.le_of_lt w)) (boxes s ⟨u,w⟩) (portion s (Nat.lt_succ_of_lt p) w) := by
  have k := portion_split s p (Nat.lt_succ_self u) w
  rwa [portion_one] at k

abbrev result (P : Profile 1) (s : Strip G P.shape) :=
  portion s P.positive (Nat.le_refl _)

theorem portion_h {s t r : Strip G X} (v : H s t r) (p : l < u) (q : u ≤ Shape.len X) :
    H (portion s p q) (portion t p q) (portion r p q) := by
  cases v with
  | join k s t =>
    unfold portion
    have e := Native.String.read_mul (N := last G) (by decide) k s t p q (selected X l u)
    rw (config := {transparency := .default}) [e]
    exact .join (low k _ _ _ _) _ _

end Band

end
end WeakUnits.Cells.Plane
