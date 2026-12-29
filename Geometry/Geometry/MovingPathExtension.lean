module
public import Geometry.PlainPathFamilies
public import Geometry.SmallLifting

@[expose] public section

/-! # Strict extension of variable prescribed paths relative to any subparameter -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

variable {X : SetPre (Augmented.cat W)} {A B : Part X} {R : Pre (Augmented.cat W)}
open Inert (domain includePart)

def Varying {D E T : PositiveDiagram W} (v : D ⟶ E) (e : Fin 2 → (E ⟶ T)) : Prop :=
  ∀ {K L : SSet.{0}} (i : K ⟶ L) [Mono i] (p : Paths e K)
    (q : Paths (fun j => v ≫ e j) L),
    paramMap v (𝟙 (Δ[1] ⊗ K)) ≫ p.val = paramMap (𝟙 D) (Δ[1] ◁ i) ≫ q.val →
    ∃ u : Paths e L, paramMap (𝟙 E) (Δ[1] ◁ i) ≫ u.val = p.val ∧
      paramMap v (𝟙 (Δ[1] ⊗ L)) ≫ u.val = q.val

theorem varying (h : Concrete.NoExtra A) (k : Concrete.NoExtra B) (v : Below A B)
    (e : Fin 2 → (Site.space B R).obj 0) (s : PathRestriction.Solves (select R v) e) :
    Varying (includePart v) (fun j => vertices k R (e j)) := by
  intro K L i m p q t
  let d := fun j => (select R v).app (e j)
  let u := decode h d L
  obtain ⟨a,rfl⟩ := (decode k e K).surjective p
  obtain ⟨b,rfl⟩ := u.surjective q
  let r := arrow (pushPath (select R v) e)
  have tr : Small.Trivial r := (Small.trivial_iff _).mpr s.1
  have : HasLiftingProperty i r := tr i m
  have c : CommSq a i r b := by
    constructor
    apply (decode h d K).injective
    apply Subtype.ext
    exact (decode_along h k v e a).trans (t.trans (decode_param h d b i).symm)
  refine ⟨decode k e L c.lift,?_,?_⟩
  · rw [← decode_param,c.fac_left]
  exact (decode_along h k v e c.lift).symm.trans
    (congrArg (fun f => (decode h d L f).val) c.fac_right)

end Prescribed
end
end WeakUnits.Geometry.Sites
