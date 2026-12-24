module
public import WeakUnits.PlanarFactors

@[expose] public section

/-! # Restricting a column or consecutive interval of a labelled panel -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Interval
variable {Q : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

namespace Fragment
variable {s : Label G X}

theorem vertical (r : Strip G P.shape) (p : l < u) (w : u ≤ P.outer.len) :
    Subword (portion r p w) (result P r) := by
  have a : Subword (portion r p w) (portion r (Nat.lt_of_le_of_lt (Nat.zero_le _) p) w) := by
    rcases Nat.eq_zero_or_pos l with rfl|q
    · exact .refl _
    exact .right (portion_split r q p w)
  apply a.trans
  rcases Nat.eq_or_lt_of_le w with rfl|q
  · exact .refl _
  exact .left (portion_split r _ q (Nat.le_refl _))

theorem horizontal (s : Label G X) (p : l < u) (w : u ≤ X.outer.len) :
    Subword (slice s p w) (product s) := by
  have a : Subword (slice s p w) (slice s (Nat.lt_of_le_of_lt (Nat.zero_le _) p) w) := by
    rcases Nat.eq_zero_or_pos l with rfl|q
    · exact .refl _
    exact .right (interval s q p w)
  apply a.trans
  rcases Nat.eq_or_lt_of_le w with rfl|q
  · exact .refl _
  exact .left (end_pair s _ q)

abbrev request (r : Strip G P.shape) (f : (theta 1).hom (topGlobe 1).obj P.shape)
    (v : (site 1).has f) : Tile G :=
  cellOf (Band.pull (N := last G) (by decide) f v r)

theorem requested (r : Strip G P.shape) (f : (theta 1).hom (topGlobe 1).obj P.shape)
    (v : (site 1).has f) : Subword (request (P := P) r f v) (result P r) := by
  let q : Theta.Hom (susp (topGlobe 0).obj) P.outer := f
  have h : (site 0).step.has q := v
  exact vertical (P := P) r (h.1.step (0 : Fin 1)) (q.outer.bound 1 (Nat.le_refl _))

abbrev part (s : Label G X) (p : l < u) (w : u ≤ X.outer.len)
    (e : Requests X l u) : Line G :=
  ⟨_,s.val.read (by decide) l u p w e⟩

end Fragment

end Panel

end
end WeakUnits.Cells.Plane
