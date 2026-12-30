module
public import WeakUnits.PurePathGluing
public import WeakUnits.Coskeleton

@[expose] public section

/-! # Simplex labels on the union of the pure core and the lower skeleton -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {a b c : (siteCat n).Obj} {Y : Pre (siteCat n)}
namespace TopInputs
variable {m k : Nat} {s : Label ((bound n).sk c) (Y.level m)}

/-- Top inputs over an entire lower labelling of one shape. -/
structure Values (s : Label ((bound n).sk c) (Y.level m)) where
  edge : Port c → (Y.obj (peak n)).obj m
  sides : ∀ i, (((bound n).unit Y).val (peak n)).app (edge i) = (bound n).move i.val s

namespace Values
variable (p : Values (Y := Y) s) (r : c ≠ (siteCat n).pt)

def read (f : (siteCat n).hom a c) (k : (union c).has f) : (Y.obj a).obj m := by
  classical
  exact if h : low n a then s.val f ((bound n).source f h) else
    (fun t : a = peak n => by
      subst a
      exact p.edge ⟨f,((inputs r f h).mp k).2⟩) ((inputs r f h).mp k).1

theorem on_low (f : (siteCat n).hom a c) (h : low n a) :
    p.read r f ((membership f r).mpr (.inr h)) = s.val f ((bound n).source f h) := by
  unfold read
  exact dite_eq_left h

theorem on_top (i : Port c) :
    p.read r i.val (.inl ((system n).coreAt i.property (peak_globe n))) = p.edge i := by
  unfold read
  exact dite_eq_right (peak_high n)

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
    exact (Label.at_eq (p.sides ⟨g,i⟩) f ((bound n).source f l)).symm
  obtain ⟨rfl,t⟩ := only_top f l
  obtain rfl := eq_of_heq t
  refine Eq.trans ?_ (Y.ident (p.read r g k)).symm
  exact congrArg (fun j : {x : (siteCat n).hom (peak n) c // (union c).has x} =>
    p.read r j.val j.property)
    (Subtype.ext (a1 := ⟨_,(union c).stable ((siteCat n).unit _) k⟩) (a2 := ⟨g,k⟩)
      ((siteCat n).left g))

def glued : Label (union c) (Y.level m) where
  val := p.read r
  natural := p.natural r


end Values

end TopInputs
end
end WeakUnits.Theta.Positive.PureSite
