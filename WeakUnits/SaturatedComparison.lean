module
public import WeakUnits.SaturatedSquare

@[expose] public section

/-! # Changing both presentations of a map onto a union of components -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace ComponentsOf
variable {S : Sub X} {T : Sub Y} {R : Sub B} {f : Map X Y}

open Degeneracy (inject)

theorem equivalent_range (t : Closed T) (p : Map X T.toSimp)
    (h : ∀ {m} (x : X.obj m), f.app x = (p.app x).val)
    (e : HEquiv p) : f.saturation = T := by
  apply Sub.ext
  intro n y
  constructor
  · intro k
    obtain ⟨x,r⟩ := image_at k
    exact t ((Y.quotient_zero _).trans r)
      ((congrArg T.has (h x)).mpr (p.app x).property)
  intro k
  let v : T.toSimp.obj 0 := T.toSimp.act (Arrow.pick 0) ⟨y,k⟩
  obtain ⟨x,r⟩ := e.onto v
  exact ⟨X.cls x,(congrArg Y.cls (h x)).trans (congrArg T.incl.components r)⟩

theorem inject_of_closed (t : Closed T) (p : Map X T.toSimp)
    (h : ∀ {m} (x : X.obj m), f.app x = (p.app x).val)
    (e : HEquiv p) : HEquiv (inject f) := by
  cases equivalent_range t p h e
  exact (congrArg HEquiv (Map.ext fun x => Subtype.ext (h x))).mpr e

variable {a : Map A X} {b : Map Y B} {g : Map A B}

theorem bridge_image (e : ∀ {n} (t : A.obj n), b.app (f.app (a.app t)) = g.app t)
    (l : HEquiv a) (r : HEquiv b) (y : Y.obj n) :
    g.saturation.has (b.app y) ↔ f.saturation.has y :=
  (image_iff (f := a.thenMap f) (g := g) (i := identity A) e
    ⟨identity _,.refl _,.refl _⟩ r y).trans
    (image_iff (f := a.thenMap f) (g := f) (j := identity Y)
      (fun _ => rfl) l ⟨identity _,.refl _,.refl _⟩ y).symm

theorem bridge_inject (e : ∀ {n} (t : A.obj n), b.app (f.app (a.app t)) = g.app t)
    (l : HEquiv a) (r : HEquiv b) :
    HEquiv (inject f) ↔ HEquiv (inject g) :=
  (inject_iff (f := a.thenMap f) (g := f) (j := identity Y)
    (fun _ => rfl) l ⟨identity _,.refl _,.refl _⟩).symm.trans
    (inject_iff (f := a.thenMap f) (g := g) (i := identity A) e
      ⟨identity _,.refl _,.refl _⟩ r)

end ComponentsOf
end WeakUnits.Pasting
