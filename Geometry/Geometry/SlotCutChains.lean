module
public import Geometry.SlotLowerSets

@[expose] public section

/-! # Each slot carries a chain in the open interval of the lattice of lower sets -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
abbrev Chains (K : Book M) (a : C) (P : K.E a → Prop) :=
  {s : Set (Cuts K a P) // s ⊆ Set.Ioo ⊥ ⊤ ∧ ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u}

def extract (A : Levels (K.R a) P) : Chains K a P :=
  ⟨{u | A.has (bits u)},fun _ h => (interior _).mp (A.across h),
    fun u h v k => (A.chain h k).imp (included u v).mp (included v u).mp⟩

def get (A : Levels (K.R a) P) {f} (h : A.has f) : Cuts K a P where
  carrier := {i | f i.val.name = true}
  lower' := by
    intro y x t
    change x.val = y.val ∨ K.R a x.val.name y.val.name at t
    rcases t with e|e
    · exact fun g => (congrArg (fun z => f z.name) e).trans g
    exact A.ideal h _ _ x.property e

theorem bits_get (A : Levels (K.R a) P) {f} (h : A.has f) : bits (get A h) = f := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [bit]
  exact ⟨fun ⟨_,e⟩ => e,fun t => ⟨A.support h i t,t⟩⟩

theorem extract_le (A B : Levels (K.R a) P) :
    extract A ≤ extract B ↔ ∀ f, A.has f → B.has f := by
  refine ⟨fun h f s => ?_,fun h _ => h _⟩
  have t : B.has (bits (get A s)) := h (show A.has (bits (get A s)) from
    (bits_get A s).symm ▸ s)
  rwa [bits_get] at t

theorem extract_injective : Function.Injective (extract (K := K) (a := a) (P := P)) := by
  intro A B e
  exact Levels.ext fun f => ⟨(extract_le _ _).mp e.le f,(extract_le _ _).mp e.ge f⟩

end
end WeakUnits.Geometry.Subdivision.SlotCuts
