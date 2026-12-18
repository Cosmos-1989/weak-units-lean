module
public import WeakUnits.TrivialTrack

@[expose] public section

/-! # Lifting a vertical homotopy fixed at both ends along any Kan fibration -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track
variable {p : Map X Y}

theorem lift_both (k : KanFibration p) (u : Below U V)
    (h : Vertical.Anodyne (inside U V)) (t : PartialMap (line U) X)
    (a b : PartialMap V X) (g : PartialMap (line V) Y)
    (l : along t 0 = a.restr u) (r : along t 1 = b.restr u)
    (old : t.post p = g.restr (mono u)) (start : a.post p = along g 0)
    (finish : b.post p = along g 1) :
    ∃ s : PartialMap (line V) X, s.restr (mono u) = t ∧ along s 0 = a ∧ along s 1 = b ∧
      s.post p = g :=
  by_perimeter u (k (frame u) (anodyne h)) t a b g l r old start finish

end Track
end WeakUnits.Pasting
