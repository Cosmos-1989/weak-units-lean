module
public import WeakUnits.IntrinsicTrees

@[expose] public section

/-! # Inert globe faces and all lower sections, by factorization -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
noncomputable section
variable {n : Nat}

variable {x y z : (shapes n).Obj}

namespace On
variable (w : Wide (theta n))
def through (z : (restricted n w).Obj) (P : ∀ {b}, (restricted n w).hom b z → Prop) :
    Part (yo (C := restricted n w) z) where
  has {a} f := ∃ b, ∃ g : (restricted n w).hom a b, ∃ i : (restricted n w).hom b z, P i ∧ (restricted n w).mul g i = f
  stable := by
    rintro a b h _ ⟨v,g,i,q,rfl⟩
    exact ⟨v,(restricted n w).mul h g,i,q,(restricted n w).assoc h g i⟩

def faces (z : (restricted n w).Obj) :=
  through w z fun {a} i => ball n a ∧ intervalOn n w i

def below (z : (restricted n w).Obj) :=
  through w z fun {a} _ => bottom n a

def regionAt (z : (restricted n w).Obj) := (faces w z).union (below w z)
end On

abbrev faces (z : (shapes n).Obj) := On.faces (site n) z
abbrev below (z : (shapes n).Obj) := On.below (site n) z
abbrev regionAt (z : (shapes n).Obj) := On.regionAt (site n) z

theorem faces_eq (z : (shapes n).Obj) : faces (n := n) z = (system n).core z := by
  apply Part.ext
  intro x f
  apply Iff.trans _ ((system n).core_iff f).symm
  constructor
  · rintro ⟨b,g,i,⟨u,v⟩,e⟩
    exact ⟨b,g,i,(ball_iff b).mp u,(interval_iff i).mp v,e⟩
  rintro ⟨b,g,i,u,v,e⟩
  exact ⟨b,g,i,⟨(ball_iff b).mpr u,(interval_iff i).mpr v⟩,e⟩

theorem below_eq (z : (shapes n).Obj) : below (n := n) z = (bound n).sk z := by
  apply Part.ext
  intro x f
  apply Iff.trans _ ((bound n).iff_factor f).symm
  constructor
  · rintro ⟨b,g,i,v,e⟩
    exact ⟨b,(bottom_iff b).mp v,g,i,e⟩
  rintro ⟨b,v,g,i,e⟩
  exact ⟨b,g,i,(bottom_iff b).mpr v,e⟩

theorem region_eq (z : (shapes n).Obj) : regionAt (n := n) z = union z := by
  change (faces z).union (below z) = _
  rw [faces_eq,below_eq]
  rfl

theorem on_shape (z : Tree n) (f : (shapes n).hom x (some z)) :
    (regionAt (n := n) (some z)).has f ↔
      (faces (n := n) (some z)).has f ∨ bottom n x := by
  erw [region_eq (n := n) (some z),faces_eq (n := n) (some z),bottom_iff (n := n) x]
  exact membership f (fun e => nomatch e)

end
end WeakUnits.Theta.Positive.PureSite.Direct
