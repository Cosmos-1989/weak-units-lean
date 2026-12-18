module
public import WeakUnits.OrderedSplits
public import WeakUnits.DiscreteProjection

@[expose] public section

/-! # Permutation and relabelling of simplicial product coordinates -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Families
open Coordinates (joint)
variable {I J : Type} {E : I → Simp} {F : J → Simp}
noncomputable section

def same (f : Map K X) (g : Map K Y) : Prop := ∃ e : SimpIso X Y, f.thenMap e.to = g

theorem refl (f : Map K X) : same f f :=
  ⟨⟨identity _,identity _,fun _ => rfl,fun _ => rfl⟩,rfl⟩

variable (u : J → I) (e : ∀ j, SimpIso (E (u j)) (F j))

def reassemble : Map (pi E) (pi F) :=
  ⟨fun t j => (e j).to.app (t (u j)),fun f t => funext fun j => (e j).to.natural f (t (u j))⟩

theorem reassemble_trivial (a : Function.Injective u) (b : Function.Surjective u) :
    TrivialFibration (reassemble u e) := by
  apply TrivialFibration.of_bijective
  · intro n s t h
    funext i
    obtain ⟨j,rfl⟩ := b i
    exact (e j).one _ (congrFun h j)
  intro n t
  have y (i) : ∃ x : (E i).obj n, ∀ (j : J) (h : i = u j),
      (e j).to.app (h ▸ x) = t j := by
    obtain ⟨k,rfl⟩ := b i
    refine ⟨(e k).inv.app (t k),fun j h => ?_⟩
    obtain rfl := a h
    exact (e k).right _
  exact ⟨fun i => (y i).choose,funext fun j => (y _).choose_spec j rfl⟩

theorem reorder {f : Map K (pi E)} {g : Map K (pi F)}
    (a : Function.Injective u) (b : Function.Surjective u)
    (h : ∀ j, same (f.thenMap (atCoord E (u j))) (g.thenMap (atCoord F j)))
    (k : TrivialFibration f) : TrivialFibration g := by
  let d j := (h j).choose
  have v : f.thenMap (reassemble u d) = g :=
    Map.ext fun t => funext fun j =>
      congrArg (fun r => Map.app r t) (h j).choose_spec
  rw [← v]
  intro Z U V i
  exact TrivialFibration.seq k (reassemble_trivial u d a b) i

end
end Families
end WeakUnits.Pasting
