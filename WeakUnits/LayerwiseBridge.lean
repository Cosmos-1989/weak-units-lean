module
public import WeakUnits.MonicExtensions

@[expose] public section

/-! # A comparison of two resolutions agreeing strictly on the common input -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {U X Y Z : Space.{1} (n+1)} {i : Hom U X} {j : Hom U Y}

theorem Anodyne.of_layers (h : Mono i) (a : ∀ m, Fibrant (layer U m)) (b : Fibrant X)
    (e : ∀ m, Invertible (Rows.level i m)) : Anodyne i := by
  have v : FibreMap (Tree.down Cylinder i) := Tree.right _ _ _
  have w : Trivial (Tree.down Cylinder i) := by
    apply Rows.invertible_of_fibre v
    intro m
    have t := Anodyne.invertible (Rows.anodyne (anodyne_up i) m) (a m)
      (Rows.fibrant (v.domain b) m)
    exact t.cancel_left (e m)
  obtain ⟨s,l,r⟩ := Trivial.mono w h (Tree.up Cylinder i) (Hom.id X) rfl
  intro A B f k x y p
  obtain ⟨g,q,t⟩ := anodyne_up i k x ((Tree.down Cylinder i).comp y) p
  exact ⟨s.comp g,(congrArg (fun u => Hom.comp u g) l).trans q,
    (congrArg (Hom.comp s) t).trans (congrArg (fun u => Hom.comp u y) r)⟩

theorem bridge (h : Mono i) (a : ∀ m, Fibrant (layer U m)) (b : Fibrant X) (c : Fibrant Y)
    (e : ∀ m, Invertible (Rows.level i m)) (d : ∀ m, Invertible (Rows.level j m)) :
    ∃ p : Hom X Y, i.comp p = j ∧ Invertible p := by
  obtain ⟨p,t⟩ := Anodyne.extend (Anodyne.of_layers h a b e) c j
  refine ⟨p,t,invertible_of_layers b c ?_⟩
  intro m
  apply (e m).cancel_left
  change Invertible (Rows.level (i.comp p) m)
  rw [t]
  exact d m

end
end WeakUnits.Rezk.Kan
