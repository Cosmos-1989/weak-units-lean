module
public import Geometry.ClosedEmbeddings
public import WeakUnits.ComponentPullback
public import WeakUnits.FibreRelations

@[expose] public section

/-! # Realization commutes with inverse images and arbitrary intersections of subobjects -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace SupportChart
variable {l k : ℕ} {U : Pasting.Sub X}

def identify (U : Pasting.Sub X) {D : Set (space X)}
    (h : Set.range (realize U.incl) = D) : space U.toSimp ≃ₜ D :=
  (homeomorphism U).trans (Homeomorph.setCongr h)

theorem identify_val (U : Pasting.Sub X) {D : Set (space X)}
    (h : Set.range (realize U.incl) = D) (x : space U.toSimp) :
    (identify U h x).val = realize U.incl x := rfl

theorem preimage (u : Pasting.Map X Y) (V : Pasting.Sub Y) :
    Set.range (realize (ComponentsOf.pull u V).incl) =
      realize u ⁻¹' Set.range (realize V.incl) := by
  ext x
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective x
  obtain ⟨m,f,q,d,h⟩ := supported p
  rw [Set.mem_preimage,atSimplex_map,through_face h d,through_face h d]
  change V.has (u.app (face s f)) ↔ V.has (face (u.app s) f)
  unfold face
  rw [u.natural]

def pullback (u : Pasting.Map X Y) (V : Pasting.Sub Y) :
    space (ComponentsOf.pull u V).toSimp ≃ₜ
      (realize u ⁻¹' Set.range (realize V.incl)) := identify _ (preimage u V)

variable {ι : Type*}

def intersect (V : ι → Pasting.Sub X) : Pasting.Sub X where
  has s := ∀ i, (V i).has s
  stable f _ h i := (V i).stable f (h i)

theorem intersection (V : ι → Pasting.Sub X) :
    Set.range (realize (intersect V).incl) =
      ⋂ i, Set.range (realize (V i).incl) := by
  ext x
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective x
  obtain ⟨m,f,q,d,h⟩ := supported p
  rw [Set.mem_iInter,through_face h d]
  exact forall_congr' fun i => (through_face h d).symm

theorem constant_point (x : X.obj 0) (p : Point n) :
    atSimplex X (X.constant x n) p = vertex X x := by
  refine (atSimplex_act (Pasting.Arrow.drop n) x p).trans ?_
  exact congrArg (atSimplex X x) (Subsingleton.elim _ _)

theorem vertex_iff {s : X.obj n} {p : Point n} {f : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ∀ i, p.weights (f i) ≠ 0) {q : Point m} (d : StdSimplex.map f q = p)
    (x : X.obj 0) :
    atSimplex X s p = vertex X x ↔ face s f = X.constant x m := by
  constructor
  · intro e
    let A := Arc.fibre (Pasting.identity X) x
    have v : A.has x := (X.constant_zero x).symm
    apply (through_face (U := A) (s := s) h d).mp
    refine ⟨vertex A.toSimp (part _ v),?_⟩
    rw [e]
    exact atSimplex_map A.incl (part _ v) _
  intro e
  rw [← d,← face_point,e,constant_point]

theorem fibre_range (u : Pasting.Map X Y) (v : Y.obj 0) :
    Set.range (realize (Arc.fibre u v).incl) = realize u ⁻¹' {vertex Y v} := by
  ext x
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective x
  obtain ⟨m,f,q,d,h⟩ := supported p
  rw [Set.mem_preimage,Set.mem_singleton_iff,atSimplex_map,vertex_iff h d,through_face h d]
  change u.app (face s f) = _ ↔ _
  unfold face
  rw [u.natural]

def fibre (u : Pasting.Map X Y) (v : Y.obj 0) :
    space (Arc.fibre u v).toSimp ≃ₜ (realize u ⁻¹' {vertex Y v}) :=
  identify _ (fibre_range u v)

end SupportChart

end
end WeakUnits.Geometry
