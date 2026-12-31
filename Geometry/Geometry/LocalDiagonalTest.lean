module
public import Geometry.InverseAcrossUnits

@[expose] public section

/-! # Testing local equivalences by the two represented endpoints on components -/
namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory
noncomputable section
variable {I : Theta.Cat} {A B U V : Full I} (P : Presented I)
theorem tested_components_bijective (f : A ⟶ B) (h : P.tested f) (k : P.models U) :
    Function.Bijective (SSet.mapπ₀ (pre f U)) := by
  have b := pre_bijective (T := U) f ((P.read_test f).mp h (read U)
    ((P.agrees.objects _).mp k))
  have e : SSet.mapπ₀ (pre f U) =
      (fun g : (project I).obj B ⟶ (project I).obj U => (project I).map f ≫ g) := by
    funext t
    obtain ⟨g,rfl⟩ := component_surjective B U t
    rfl
  rw [e]
  exact b

def TwoTests (f : A ⟶ B) (U V : Full I) : Prop :=
  Function.Surjective (SSet.mapπ₀ (pre f U)) ∧
    Function.Injective (SSet.mapπ₀ (pre f V))

variable (f : A ⟶ B) (u : A ⟶ U) (v : B ⟶ V) (k : U ⟶ V)

theorem make_diagonal (s : SinglePath (f ≫ v) (u ≫ k))
    (hU : Fibrant U) (hV : Fibrant V) (t : TwoTests f U V) :
    ∃ d : B ⟶ U, SinglePath (f ≫ d) u ∧ SinglePath (d ≫ k) v := by
  obtain ⟨a,e⟩ := t.1 (component u)
  obtain ⟨d,rfl⟩ := component_surjective B U a
  rw [component_pre] at e
  refine ⟨d,SinglePath.of_component hU e,SinglePath.of_component hV (t.2 ?_)⟩
  rw [component_pre,component_pre,← Category.assoc,← component_post,e,
    component_post,s.same_component]

end
end WeakUnits.Geometry.Sites.Presented
