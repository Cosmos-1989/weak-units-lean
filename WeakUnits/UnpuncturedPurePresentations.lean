module
public import WeakUnits.TermPresentations

@[expose] public section

/-! # The ordinary pure presentation category with the principal globe retained -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Strings Collapse Rect Attachment
open Ordinary Bar
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv SimpIso)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}
    {p : Cell P} {x y : (siteCat n).Obj}

structure FullPresentation (p : Cell P) where
  src : (siteCat n).Obj
  high : ¬ low n src
  label : P.obj src
  value : total high label = p

def allPresentations (p : Cell P) : Category.{0,0} where
  Obj := FullPresentation p
  Hom i j := { f : (siteCat n).hom i.src j.src //
    (system n).active f ∧ P.res f j.label = i.label }
  one _ := ⟨_,(system n).active_id _,P.ident _⟩
  mul f g := ⟨_,(system n).active_mul f.property.1 g.property.1,
    (P.comp f.val g.val _).symm.trans
      ((congrArg (P.res f.val) g.property.2).trans f.property.2)⟩
  left f := Subtype.ext ((siteCat n).left f.val)
  right f := Subtype.ext ((siteCat n).right f.val)
  assoc f g h := Subtype.ext ((siteCat n).assoc f.val g.val h.val)

def apex (p : Cell P) : FullPresentation p := ⟨peak n,peak_high n,p,total_peak p⟩

def root (i : FullPresentation p) : (allPresentations p).Hom (apex p) i :=
  ⟨principal i.high,principal_active i.high,i.value⟩

theorem root_unique (i : FullPresentation p) (f : (allPresentations p).Hom (apex p) i) :
    f = root i :=
  Subtype.ext (principal_unique i.high f.property.1)

def includeProper (p : Cell P) :
    Ordinary.Fun (presentations p) (allPresentations p) where
  obj i := ⟨i.src,i.high,i.label,i.value⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl

theorem missing (i : FullPresentation p) :
    i = apex p ∨ ∃ u, (includeProper p).obj u = i := by
  by_cases h : (system n).globe i.src
  · obtain ⟨a,k,t,v⟩ := i
    obtain rfl : a = peak n := high_globe h k
    have e : t = p := (total_peak t).symm.trans v
    subst t
    exact .inl rfl
  exact .inr ⟨⟨i.src,i.high,h,i.label,i.value⟩,rfl⟩

end
end WeakUnits.Theta.Positive.PureSite.Term
