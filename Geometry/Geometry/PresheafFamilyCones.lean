module
public import Geometry.MarkedFamilyCones
public import Geometry.PushoutPresheaves

@[expose] public section

/-! # Small sums and products of arbitrary simplicial presheaves in the ambient functor category -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Explicit
variable (Y : I → Pre C) {V : Full C}

abbrev terms (i : I) := simplicial (Y i)
abbrev tagged := simplicial (fullSum Y)
abbrev tuples := simplicial (fullProd Y)
abbrev inject (i : I) := transform (includeSum Y i)
abbrev project (i : I) := transform (Assembly.project Y i)

def desc (f : ∀ i, terms Y i ⟶ V) : tagged Y ⟶ V :=
  maps _ _ (Sums.casesMap (Y := Y) (fun i => readMap (f i)))

def lift (f : ∀ i, V ⟶ terms Y i) : V ⟶ tuples Y :=
  maps _ _ (gather (Y := Y) (fun i => readMap (f i)))

theorem inject_desc (f : ∀ i, terms Y i ⟶ V) (i : I) : inject Y i ≫ desc Y f = f i :=
  read_injective (Transform.ext fun _ _ _ => rfl)

theorem lift_project (f : ∀ i, V ⟶ terms Y i) (i : I) : lift Y f ≫ project Y i = f i :=
  read_injective (Transform.ext fun _ _ _ => rfl)

theorem sum_ext {u v : tagged Y ⟶ V} (h : ∀ i, inject Y i ≫ u = inject Y i ≫ v) : u = v := by
  apply read_injective
  apply Transform.ext
  intro x m a
  exact congrArg (fun g : terms Y a.1 ⟶ V => ((readMap g).val x).app (m := m) a.2) (h a.1)

theorem prod_ext {u v : V ⟶ tuples Y} (h : ∀ i, u ≫ project Y i = v ≫ project Y i) : u = v := by
  apply read_injective
  apply Transform.ext
  intro x m a
  exact funext fun i => congrArg (fun g => ((readMap g).val x).app (m := m) a) (h i)

def isSum : IsColimit (Cofan.mk (tagged Y) (inject Y)) :=
  Cofan.IsColimit.mk _ (fun t => desc Y t.inj) (fun t => inject_desc Y t.inj)
    (fun t _ h => sum_ext Y fun i => (h i).trans (inject_desc Y t.inj i).symm)

def isProduct : IsLimit (Fan.mk (tuples Y) (project Y)) :=
  Fan.IsLimit.mk _ (fun t => lift Y t.proj) (fun t => lift_project Y t.proj)
    (fun t _ h => prod_ext Y fun i => (h i).trans (lift_project Y t.proj i).symm)

def sumIso : tagged Y ≅ ∐ terms Y :=
  (isSum Y).coconePointUniqueUpToIso (coproductIsCoproduct _)

def prodIso : tuples Y ≅ ∏ᶜ terms Y :=
  (isProduct Y).conePointUniqueUpToIso (productIsProduct _)

theorem sum_injection (i : I) : inject Y i ≫ (sumIso Y).hom = Sigma.ι (terms Y) i :=
  (isSum Y).comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) ⟨i⟩

theorem prod_projection (i : I) : (prodIso Y).hom ≫ Pi.π (terms Y) i = project Y i :=
  (isProduct Y).conePointUniqueUpToIso_hom_comp (productIsProduct _) ⟨i⟩

end Explicit

end
end WeakUnits.Geometry.Sites.MarkedCompletion
