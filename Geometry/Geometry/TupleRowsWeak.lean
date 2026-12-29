module
public import Geometry.TupleCube
public import Geometry.BrownProducts
public import Geometry.TransportedTupleIndex

@[expose] public section

/-! # Testing equivalence on a fixed tuple using only its row and its objects -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Presented (fibrantDiagrams)
variable {I : Theta.Cat}
namespace Index
variable {x y : Index I} {U V : Full (delta I)} {m : ℕ}

theorem product_weak {J : Type} (u : ∀ _ : J, row U 0 ⟶ row V 0)
    (h : Fibrant U) (k : Fibrant V) (e : ∀ j, pointwise I (u j)) :
    pointwise I (Limits.Pi.map (f := fun _ => row U 0) (g := fun _ => row V 0) u) := by
  let := Recognition.model (fibrantDiagrams I)
  have test {A B : Full I} (p : A ⟶ B) :=
    (Recognition.equivalences (fibrantDiagrams I) p).trans (Presented.basic_iff p)
  exact (test _).mp (ProperPullbacks.product u (fun _ => (input U 0 h).1)
    (fun _ => (input V 0 k).1) (fun j => (test _).mpr (e j)))

variable (p : U ⟶ V) {u : Tuple.Points (read U) m} {v : Tuple.Points (read V) m}
    (e : Tuple.send (readMap p) u = v)

theorem along_vertices : onVertices (along p e) =
    Limits.Pi.map (f := fun _ : Fin (m+1) => row U 0) (g := fun _ => row V 0)
      (fun _ => transport p 0) := by
  apply Pi.hom_ext
  intro j
  rw [Limits.Pi.map_π]
  exact onVertices_proj (along p e) j

theorem two_rows (h : Fibrant U) (k : Fibrant V)
    (w : pointwise I (transport p m)) (t : pointwise I (transport p 0)) :
    pointwise I (onFibre (along p e)) ∧ pointwise I (onDerived (along p e)) := by
  have a : onRow (along p e) = transport p m := by
    change restrict U (Pasting.Arrow.ident m) ≫ transport p m = _
    rw [restrict_id,Category.id_comp]
  have r := fibre_weak (along p e) h k (a.symm ▸ w)
    (by rw [along_vertices]; exact product_weak _ h k (fun _ => t))
  exact ⟨r,(derived_weak_iff _ h k).mpr r⟩

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
