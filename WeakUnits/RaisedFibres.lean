module
public import WeakUnits.FibreChange

@[expose] public section

/-! # All reduced presentations of a raised principal arrow come from the lower site -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
namespace Ambient
variable {n : Nat} (T : SetPre (theta (n+1)))

variable {r : (lower T).obj (topGlobe n).obj}

def raised (p : Fibre (lower T) r) : Fibre T (raise T r) where
  shape := (inc n).obj p.shape
  label := p.label
  nd := (pull_nd (Reduction.inclusion n) (X := T) (a := p.shape) _).mp p.nd
  over := (total_raise T (x := p.shape) p.label).trans (congrArg (raise T) p.over)

theorem on_image (p q : Fibre (lower T) r) :
    p.Refines q ↔ (raised T p).Refines (raised T q) := by
  constructor
  · rintro ⟨f,h,e⟩
    exact ⟨_,(GlobeFaces.include_active n f).mpr h,e⟩
  rintro ⟨f,h,e⟩
  obtain ⟨g,rfl⟩ := (Reduction.inclusion n).full (x := p.shape) (y := q.shape) f
  exact ⟨g,(GlobeFaces.include_active n g).mp h,e⟩

theorem raised_inj : Function.Injective (raised T (r := r)) := by
  rintro ⟨x,a,u,h⟩ ⟨y,b,v,k⟩ e
  obtain rfl : x = y := injective n (congrArg Fibre.shape e)
  have t := Fibre.label_heq e
  exact Fibre.ext (congrArg (Sigma.mk x) (eq_of_heq t))

theorem raised_onto (k : Effective T) (q : Fibre T (raise T r)) :
    ∃ p : Fibre (lower T) r, raised T p = q := by
  rcases q with ⟨x,a,u,h⟩
  have l := low_of_total k a u (h.symm ▸ degenerate T r)
  obtain ⟨y,rfl⟩ := (Reduction.low_iff n x).mp l
  exact ⟨⟨y,a,(pull_nd (Reduction.inclusion n) (X := T) (a := y) _).mpr u,
    raise_injective T ((total_raise T (x := y) a).symm.trans h)⟩,rfl⟩

def change (k : Effective T) (r : (lower T).obj (topGlobe n).obj) :
    FibreChange (N := lower T) (M := T) r (raise T r) where
  all := ⟨raised T,on_image T,raised_inj T,raised_onto T k⟩
  restrict p := not_congr (Reduction.included_globe n p.shape).symm
  rigid := by
    intro h p q
    obtain ⟨a,rfl⟩ := raised_onto T k p
    obtain ⟨b,rfl⟩ := raised_onto T k q
    intro f g u v t w
    obtain ⟨c,rfl⟩ := (Reduction.inclusion n).full (x := a.shape) (y := b.shape) f
    obtain ⟨d,rfl⟩ := (Reduction.inclusion n).full (x := a.shape) (y := b.shape) g
    exact congrArg (inc n).map (h a b c d ((GlobeFaces.include_active n c).mp u)
      ((GlobeFaces.include_active n d).mp v) t w)

end Ambient
end
end WeakUnits.Theta
