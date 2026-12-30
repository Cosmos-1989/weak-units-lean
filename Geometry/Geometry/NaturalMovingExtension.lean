module
public import Geometry.NaturalMovingPaths
public import Geometry.SmallLifting

@[expose] public section

/-! # Simultaneous extension of natural homotopies across arbitrary parameter monomorphisms -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
open Theta.Indexed.Parameters
variable {W : Wide I} {M N : Source (Index J) (Augmented.cat W)}
    {T : J ⥤ PositiveDiagram W} {K L : SSet.{0}}
open SSet MonoidalCategory Joyal.Prism
def Varying {D E : J ⥤ PositiveDiagram W} (v : D ⟶ E) (e : Fin 2 → (E ⟶ T)) : Prop :=
  ∀ {K L : SSet.{0}} (i : K ⟶ L) [Mono i] (p : Paths e K)
    (q : Paths (fun j => v ≫ e j) L),
    external v (𝟙 (Δ[1] ⊗ K)) ≫ p.val = external (𝟙 D) (Δ[1] ◁ i) ≫ q.val →
    ∃ u : Paths e L, external (𝟙 E) (Δ[1] ◁ i) ≫ u.val = p.val ∧
      external v (𝟙 (Δ[1] ⊗ L)) ≫ u.val = q.val

theorem varying (h : EmptyAt (discreteData M)) (k : EmptyAt (discreteData N))
    (v : SourceMap M N) (e : Fin 2 → (Mapping N T) _⦋0⦌)
    (s : PathRestriction.Solves (Theta.Indexed.project v (extend T)) e) :
    Varying (along v) (fun j => endpoint k (e j)) := by
  unfold Varying
  rw [funext (along_end h k v e)]
  intro K L i m p q t
  let d := fun j => (restrictTo v T).app _ (e j)
  obtain ⟨a,rfl⟩ := (decode k e K).surjective p
  obtain ⟨b,rfl⟩ := (decode h d L).surjective q
  let r := arrow (pushPath (Theta.Indexed.project v (extend T)) e)
  have tr : Small.Trivial r := (Small.trivial_iff _).mpr s.1
  have : HasLiftingProperty i r := tr i m
  have c : CommSq a i r b := by
    constructor
    apply (decode h d K).injective
    apply Subtype.ext
    exact (decode_along h k v e a).trans (t.trans (decode_param h d b i).symm)
  have : c.HasLift := this.sq_hasLift c
  refine ⟨decode k e L c.lift,?_,?_⟩
  · exact (decode_param k e c.lift i).symm.trans
      (congrArg (fun f => (decode k e K f).val) c.fac_left)
  exact (decode_along h k v e c.lift).symm.trans
    (congrArg (fun f => (decode h d L f).val) c.fac_right)

end
end WeakUnits.Geometry.Sites.Diagrams.Families
