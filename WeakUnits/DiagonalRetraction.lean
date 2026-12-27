module
public import WeakUnits.DiagonalSlide

@[expose] public section

/-! # Two homotopies for the horizontal inclusion of a fibrant simplicial space -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

namespace Embedding
variable {K L : Space.{u} 0} {A B : Space.{v} 1}

theorem sample_injective {f g : Hom (spread K) A} (e : sample f = sample g) : f = g :=
  (place_sample f).symm.trans ((congrArg place e).trans (place_sample g))

def spreadMap (p : Hom K L) : Hom (spread K) (spread L) :=
  place (p.comp (unit L))

theorem sample_natural (p : Hom K L) (f : Hom (spread L) A) :
    sample ((spreadMap p).comp f) = p.comp (sample f) :=
  congrArg (fun t => Hom.comp t (along f)) (sample_place (p.comp (unit L)))

theorem sample_flat (t : Hom K (front A)) :
    sample ((project K).comp (flatten t)) = t.comp (includeRow A) :=
  (sample_project _).trans (congrArg (fun u => Hom.comp u (includeRow A)) (taken t))

theorem retract_row {X : Space.{1} 1} (d : Fibrant X) :
    ∃ s : Hom (diagonal X) (front X),
      Homotopic (flatten (Hom.id (front X))) (flatten ((includeRow X).comp s)) ∧
      Homotopic (place (Hom.id (diagonal X))) (place (s.comp (includeRow X))) := by
  obtain ⟨g,e⟩ := restrict_surjective (tested (diagonal X) d) (place (Hom.id _))
  let s := takeRow g
  have a : (project (diagonal X)).comp g = place (s.comp (includeRow X)) :=
    sample_injective ((sample_project g).trans (sample_place _).symm)
  rw [a] at e
  refine ⟨s,restrict_injective (tested (front X) d) ?_,e⟩
  have b : (project (front X)).comp (flatten (Hom.id (front X))) =
      (spreadMap (includeRow X)).comp (place (Hom.id (diagonal X))) := by
    apply sample_injective
    rw [sample_flat,sample_natural,sample_place]
    rfl
  have c : (project (front X)).comp (flatten ((includeRow X).comp s)) =
      (spreadMap (includeRow X)).comp (place (s.comp (includeRow X))) := by
    apply sample_injective
    rw [sample_flat,sample_natural,sample_place]
    rfl
  rw [b,c]
  exact e.pre _

end Embedding
end
end WeakUnits.Rezk.Kan
