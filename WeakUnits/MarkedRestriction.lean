module
public import WeakUnits.InvertingFunctors

@[expose] public section

/-! # From the parameterized mapping property to a trivial fibration -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
variable {A X Y Z : Space.{1} 1} {K : Space.{1} 0} {M : X.pt edge 0 → Prop}

variable {i : Hom X Y}

theorem mono_pre (m : Mono i) (d : Fibrant Z) : FibreMap (pre i Z) := by
  rintro _ ⟨T,U,j,rfl⟩
  apply transpose_lift
  apply m.ortho_iff.mpr
  exact transpose_lift ((d.pre_large (range i)).lift U j)

theorem marked_fibre (m : Mono i) (d : Fibrant Z)
    (h : Lands (selected M Z) (restrict i Z)) : FibreMap (markedPre h) := by
  intro t v a b e
  obtain ⟨w,u,k⟩ := (mono_pre m d).zero t v a (b.comp (incl _))
    (congrArg (fun g => Hom.comp g (incl (selected M Z))) e)
  exact ⟨w,u,Hom.ext fun x => Subtype.ext (app_eq k x)⟩

theorem marked_criterion (h : Lands (selected M Z) (restrict i Z))
    (surj : ∀ {K : Space.{1} 0} (g : Hom (family X K) Z), Accepts M g →
      ∃ a : Hom (family Y K) Z, Homotopic ((withParam i K).comp a) g)
    (inj : ∀ {K : Space.{1} 0} {a b : Hom (family Y K) Z},
      Homotopic ((withParam i K).comp a) ((withParam i K).comp b) → Homotopic a b) :
    Invertible (markedPre h) := by
  apply of_test
  · intro K u
    let v := u.comp (incl (selected M Z))
    have e : Lands (selected M Z) v := fun t => (u.app t).property
    obtain ⟨g,a⟩ := surj (unpack v) (accepts_unpack e)
    refine ⟨enclose g,Closed.reflect (selected_closed _ _) ?_⟩
    have k := a.enclosed
    erw [enclose_unpack] at k
    exact k
  intro K a b e
  have v := (e.post (incl (selected M Z))).unpacked
  have t := (inj (K := K) (a := unpack a) (b := unpack b) v).enclosed
  erw [enclose_unpack,enclose_unpack] at t
  exact t

theorem marked_trivial (m : Mono i) (d : Fibrant Z)
    (h : Lands (selected M Z) (restrict i Z)) (v : Invertible (markedPre h)) :
    Trivial (markedPre h) := by
  obtain ⟨s,a,b⟩ := v
  exact (marked_fibre m d h).trivial s (fun t => a.pre t) b.symm

end MG

end
end WeakUnits.Rezk.Kan
