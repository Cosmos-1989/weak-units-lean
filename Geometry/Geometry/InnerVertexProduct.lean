module
public import Geometry.ModelPresentations
public import WeakUnits.TupleFibrant

@[expose] public section

/-! # The inner vertex map of an outer row as a map to a categorical product -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open WeakUnits.Geometry.Sites.Recognition (model acyclic)
open Presented (fibrantDiagrams)
variable {I : Theta.Cat} {A B : Full I} (Y : Full (delta I)) (m : ℕ)

abbrev row := simplicial (lane (read Y) m)
abbrev vertices := ∏ᶜ (fun _ : Fin (m+1) => row Y 0)
abbrev proj (j : Fin (m+1)) : vertices Y m ⟶ row Y 0 :=
  Pi.π (fun _ : Fin (m+1) => row Y 0) j
abbrev node (j : Fin (m+1)) : row Y m ⟶ row Y 0 :=
  transform (Tuple.atVertex (read Y) j)

def evaluate : row Y m ⟶ vertices Y m := Pi.lift (node Y m)

theorem evaluate_node (j : Fin (m+1)) : evaluate Y m ≫ proj Y m j = node Y m j :=
  by simp [evaluate,proj]

theorem lift (k : Fibrant Y) (f : A ⟶ B) (h : Mono f) (w : pointwise I f) :
    HasLiftingProperty f (evaluate Y m) := by
  constructor
  intro t r q
  have v (x) : VerticalTest ((readMap f).val x) :=
    Pasting.KanTest.vertical ((Pasting.weakMap_iff _).mp ((pointwise_iff f).mp w x))
      ((mono_iff f).mp h x)
  have c (j : Fin (m+1)) : f ≫ (r ≫ proj Y m j) = t ≫ node Y m j := by
    rw [← Category.assoc,← q.w,Category.assoc,evaluate_node]
  obtain ⟨z,l,b⟩ := Tuple.lift_nodes ((fibrant_iff _).mp k) (readMap f) ((mono_iff f).mp h)
    v (readMap t) (fun j => readMap (r ≫ proj Y m j)) (fun j => congrArg readMap (c j))
  refine ⟨⟨maps _ _ z,read_injective l,?_⟩⟩
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,evaluate_node]
  exact read_injective (b j)

theorem fibration : letI := model (fibrantDiagrams I)
    Fibrant Y → Fibration (evaluate Y m) := by
  intro k
  refine (Recognition.fibration _ _).mpr ?_
  intro X Z f g
  exact lift Y m k f g.1 ((Presented.basic_iff _).mp g.2)

end
end WeakUnits.Geometry.Sites.InnerTuples
