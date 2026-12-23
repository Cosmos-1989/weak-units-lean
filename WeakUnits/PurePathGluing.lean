module
public import WeakUnits.PureTopSections

@[expose] public section

/-! # Gluing the top input paths to a prescribed lower path -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {a b c : (siteCat n).Obj} {Y : Pre (siteCat n)}
open Pasting.Arc (atEnd)
variable {e : Fin 2 → (Y.obj c).obj 0} {s : Label ((bound n).sk c) (Y.level 1)}
namespace InputPaths
variable (p : InputPaths e s) (r : c ≠ (siteCat n).pt)


def read (f : (siteCat n).hom a c) (k : (union c).has f) : (Y.obj a).obj 1 := by
  classical
  exact if h : low n a then lower s f h else
    (fun t : a = peak n => by
      subst a
      exact p.edge ⟨f,((inputs r f h).mp k).2⟩) ((inputs r f h).mp k).1

theorem on_low (f : (siteCat n).hom a c) (h : low n a) :
    p.read r f ((membership f r).mpr (.inr h)) = lower s f h := by
  unfold read
  exact dite_eq_left h

theorem on_top (i : Port c) :
    p.read r i.val (.inl ((system n).coreAt i.property (peak_globe n))) = p.edge i := by
  unfold read
  rw [dite_eq_right (peak_high n)]

theorem natural (f : (siteCat n).hom a b) (g : (siteCat n).hom b c) (k : (union c).has g) :
    p.read r ((siteCat n).mul f g) ((union c).stable f k) =
      (Y.act f).app (p.read r g k) := by
  by_cases h : low n b
  · have v : b ≠ (siteCat n).pt := by
      rintro rfl
      cases c with
      | none => exact r rfl
      | some => cases g
    rw [p.on_low r _ (low_pre f h v),p.on_low r g h]
    exact s.natural f g ((bound n).source g h)
  obtain ⟨rfl,i⟩ := (inputs r g h).mp k
  by_cases l : low n a
  · rw [p.on_low r _ l,p.on_top r ⟨g,i⟩]
    exact (p.sides ⟨g,i⟩ f l).symm
  obtain ⟨rfl,t⟩ := only_top f l
  obtain rfl := eq_of_heq t
  refine Eq.trans ?_ (Y.ident (p.read r g k)).symm
  exact congrArg (fun j : {x : (siteCat n).hom (peak n) c // (union c).has x} =>
    p.read r j.val j.property)
    (Subtype.ext (a1 := ⟨_,(union c).stable ((siteCat n).unit _) k⟩) (a2 := ⟨g,k⟩)
      ((siteCat n).left g))

def glued : Label (union c) (Y.level 1) where
  val := p.read r
  natural := p.natural r

theorem endpoints (j) : (evaluate Y (union c)).app (e j) =
    atEnd (X := space (union c) Y) (p.glued r) j := by
  apply Label.ext
  intro a f k
  change (Y.act f).app (e j) = atEnd (p.read r f k) j
  by_cases h : low n a
  · rw [p.on_low r f h]
    exact (p.rim f h j).symm
  obtain ⟨rfl,u⟩ := (inputs r f h).mp k
  rw [p.on_top r ⟨f,u⟩]
  exact (p.ends ⟨f,u⟩ j).symm

end InputPaths

end
end WeakUnits.Theta.Positive.PureSite
