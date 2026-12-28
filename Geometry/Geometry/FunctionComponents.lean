module
public import Geometry.FreeSphereTest
public import Geometry.SmallInternalHom
public import WeakUnits.ComponentFunctionSpace

@[expose] public section

/-! # Classifying the full function complex by functions on components -/

namespace WeakUnits.Geometry.Small
open CategoryTheory Opposite
open scoped Simplicial
open SSet
noncomputable section
variable {K L M : SSet.{0}} {X Y : Pasting.Simp} {n k : ℕ}

def relabel (K L : SSet.{0}) :
    ((fromSet K).components → (fromSet L).components) ≃ (π₀ K → π₀ L) :=
  Equiv.arrowCongr (components K) (components L)

def classify (K L : SSet.{0}) : Mapping K L ⟶ discrete (π₀ K → π₀ L) :=
  arrow ((Pasting.Functions.classify (fromSet K) (fromSet L)).thenMap
    (Pasting.onDiscrete (relabel K L)))

theorem classify_trivial (K : SSet.{0}) (h : ZeroType L) :
    Trivial (classify K L) := by
  apply (trivial_iff _).mpr
  exact Pasting.TrivialFibration.seq (Pasting.Functions.classify_trivial (fromSet K) ((zero_iff _).mp h))
    (Pasting.TrivialFibration.of_bijective (p := Pasting.onDiscrete (relabel K L))
      (fun _ => (relabel K L).injective) (fun _ => (relabel K L).surjective))

def vertexMap (f : K ⟶ L) : (Mapping K L) _⦋0⦌ :=
  Theta.DiscreteTarget.point (extract f)

theorem relabel_map (f : K ⟶ L) :
    relabel K L (extract f).components = mapπ₀ f := by
  funext c
  induction c with
  | mk x => rfl

theorem classify_vertex (f : K ⟶ L) :
    (classify K L).app (op ⦋0⦌) (vertexMap f) = mapπ₀ f :=
  (congrArg (relabel K L) (Pasting.Functions.classify_point (extract f))).trans (relabel_map f)

theorem constant_components (h : ZeroType L) (f g : K ⟶ L) :
    Large.Path f g ↔ mapπ₀ f = mapπ₀ g := by
  rw [path_iff,← relabel_map,← relabel_map g,(relabel K L).injective.eq_iff]
  constructor
  · intro a
    funext c
    exact Quotient.inductionOn c fun x => a.vertices x
  intro a
  exact Pasting.Truncated.maps ((zero_iff L).mp h) (fun x => congrFun a ((fromSet K).cls x))

theorem zero_mapping (K : SSet.{0}) (h : ZeroType L) :
    ZeroType (Mapping K L) :=
  (zero_iff _).mpr (Pasting.Functions.mapping_truncated (fromSet K) ((zero_iff _).mp h))

end
end WeakUnits.Geometry.Small
