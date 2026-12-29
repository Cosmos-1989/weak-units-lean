module
public import Geometry.StrictMulticoequalizer

@[expose] public section

/-! # The collapse of a free presentation on each of the three skeletons -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Dimension Theta.Dimension.Quotients
namespace CollapseQuotient
variable {C : Theta.Cat} {n : ℕ} {x y z : (theta n).Obj}

open Theta.GlobularTest (UniversalQuotient)

def PresentedByRelations (X : SetPre (theta n)) :=
  ∀ {x} (a : X.obj x), ∃ (y : (theta n).Obj) (p : (theta n).hom x y)
    (b : X.obj y) (u : UniversalQuotient (Support.thetaSystem n) X p a)
    (hp : Split p), OnGenerators X b ∧ OnArrows X b ∧ X.res p b = a ∧
    total (X := X) b = total (X := X) a ∧
    IsSplitEpi ((embedding n).map p) ∧ Nonempty (IsColimit (quotient a u hp)) ∧
    ∀ {w} (q : (theta n).hom x w) (c : X.obj w), Split q → OnGenerators X c →
      X.res q c = a → y = w ∧ HEq p q ∧ HEq b c

theorem present {X : SetPre (theta n)} (k : Effective X) : PresentedByRelations X := by
  intro t a
  obtain ⟨w,p,b,hp,h,l,rfl,d,v,_⟩ := k.classification a
  have u := GlobularTest.universal hp (reflected p l) (imposed p b)
  exact ⟨w,p,b,u,hp,h,l,rfl,d,split hp,⟨colimit _ u hp⟩,v⟩

/-- The relations on the original generating cells exhibit a colimit in
the full category of strict Segal presheaves for each free extension. -/
theorem lemma_5_2 (A : Rewriting.FreeTower) :
    PresentedByRelations A.L ∧ PresentedByRelations A.H ∧ PresentedByRelations A.T :=
  ⟨present A.effective₁_four,present A.effective₂_four,present A.effective₃_four⟩

end CollapseQuotient
end
end WeakUnits.Geometry.Sites
