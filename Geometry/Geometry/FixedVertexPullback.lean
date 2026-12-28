module
public import Geometry.ArrowDiagrams

@[expose] public section

/-! # The Kan complex of fixed-vertex simplices as a pullback of the internal hom -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings push Detected detect_string)

open Large (encode decode simplex delta)
variable {P Q : SSet.{1}} {x : Vertices X m}

open CategoryTheory.Limits
open SimplicialHo (diagrams)

theorem pullback_of_fixed {T : SSet.{1}} (x : Vertices X m)
    (e : diagrams Δ[m] X ⟶ T) (t : ⊤_ SSet.{1} ⟶ T)
    (h : ∀ {P : SSet.{1}} (p : P ⟶ diagrams Δ[m] X) (u : P ⟶ ⊤_ SSet.{1}),
      p ≫ e = u ≫ t ↔ Fixed x (MonoidalClosed.uncurry p)) :
    IsPullback (includeMaps x) (Limits.terminal.from _) e t := by
  have hc : includeMaps x ≫ e = Limits.terminal.from _ ≫ t := by
    apply (h _ _).mpr
    rw [includeMaps,uncurry_curry]
    exact evaluate_fixed x
  let c (s : PullbackCone e t) := (h s.fst s.snd).mp s.condition
  refine ⟨⟨hc⟩,⟨PullbackCone.IsLimit.mk hc (fun s => classifying (c s))
    (fun s => classifying_include (c s)) (fun _ => Limits.terminal.hom_ext _ _) ?_⟩⟩
  intro s f d _
  let _ := includeMaps_mono x
  exact (cancel_mono (includeMaps x)).mp (d.trans (classifying_include (c s)).symm)

abbrev tuples (X : SSet.{1}) (m : ℕ) := ∏ᶜ (fun _ : Fin (m+1) => X)

def restrictVertices (X : SSet.{1}) (m : ℕ) : diagrams Δ[m] X ⟶ tuples X m :=
  Pi.lift (fun i => atVertex X i)

def pointTuple (x : Vertices X m) : ⊤_ SSet.{1} ⟶ tuples X m :=
  Pi.lift (fun i => SSet.const (Y := X) (x i))

theorem fixed_pullback (x : Vertices X m) :
    IsPullback (includeMaps x) (Limits.terminal.from _)
      (restrictVertices X m) (pointTuple x) := by
  apply pullback_of_fixed
  intro P p u
  have j (i : Fin (m+1)) : restrictVertices X m ≫ Pi.π _ i = atVertex X i := by
    simp [restrictVertices]
  have k (i : Fin (m+1)) : pointTuple x ≫ Pi.π _ i = SSet.const (Y := X) (x i) := by
    simp [pointTuple]
  constructor
  · intro h i
    have w := congrArg (fun t => t ≫ Pi.π (fun _ : Fin (m+1) => X) i) h
    erw [Category.assoc,Category.assoc,j,k,SSet.comp_const,atVertex_comp] at w
    exact w
  intro h
  apply Pi.hom_ext
  intro i
  erw [Category.assoc,Category.assoc,j,k,SSet.comp_const,atVertex_comp]
  exact h i

end
end WeakUnits.Geometry.Rectangular
