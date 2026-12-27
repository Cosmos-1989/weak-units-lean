module
public import WeakUnits.CommonReplacement
public import WeakUnits.FirstCollapse

@[expose] public section

/-! # The proper part of a pure globe and its two lower faces -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
variable (r : Disks.Pair n)

abbrev small : (siteCat n).Obj := some ⟨r.low,pure_globe n _ r.isLow⟩
abbrev large : (siteCat n).Obj := some ⟨r.high,pure_globe n _ r.isHigh⟩

def face (e : Bool) : (siteCat n).hom (small r) (large r) :=
  ⟨r.faces.face e,inert_mem n _ (r.faces.embedded e)⟩

def sides : GlobeFaces (system n) (small r) (large r) where
  face := face r
  embedded e := r.faces.embedded e
  misses e := r.faces.misses e
  cover := by
    rintro (_|x) f k
    · cases f
    obtain ⟨e,g,p⟩ := r.faces.cover f.val k
    have u : (site n).has ((theta n).mul g (r.faces.face e)) := p.symm ▸ f.property
    exact ⟨e,⟨g,hereditary n (inert_mem n _ (r.faces.embedded e)) u⟩,Subtype.ext p⟩
  meet := by
    rintro (_|x) f g
    · cases f
    constructor
    · intro h
      have p := (r.faces.meet f.val g.val).mp (congrArg Subtype.val h)
      exact ⟨Subtype.ext p.1,p.2⟩
    rintro ⟨rfl,k⟩
    exact Subtype.ext ((r.faces.meet f.val f.val).mpr ⟨rfl,k⟩)

abbrev skin := (system n).proper (large r)
theorem side (e) : (skin r).has (x := small r) (face r e) :=
  ((system n).proper_iff _).mpr ((sides r).misses e)

theorem detect {K : SetPre (siteCat n)} {a b : Site.Label (skin r) K}
    (e : ∀ i, a.val _ (side r i) = b.val _ (side r i)) : a = b := by
  apply Site.Label.ext
  intro x f k
  obtain ⟨i,g,rfl⟩ := (sides r).cover f (((system n).proper_iff _).mp k)
  exact (a.natural g _ (side r i)).trans
    ((congrArg (K.res g) (e i)).trans (b.natural g _ (side r i)).symm)

end Fold

end
end WeakUnits.Theta.Positive.PureSite
