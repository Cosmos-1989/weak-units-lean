module
public import Geometry.ChangeOfFibre

@[expose] public section

/-! # Strict comparison of the Θ operators on morphisms of the ambient categories -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}


open Theta Site Collapse Dimension
open Labelled

variable {T : SetPre (theta (n+1))}
    {x : (Ambient.lower T).obj (topGlobe n).obj}

theorem raising (k : Effective T) (h : Fibre.Rigid (Ambient.lower T) x)
    {p q : Labelled (Ambient.lower T) x} (f : p ⟶ q) :
    ((transportAll (Ambient.change T k x) h).functor.map f).val =
      (Ambient.inc n).map f.val := by
  have u := (Ambient.change T k x).rigid h
  let a := (transportAll (Ambient.change T k x) h).functor
  exact u (a.obj p).data (a.obj q).data _ _ (a.map f).property.1
    ((GlobeFaces.include_active n _).mpr f.property.1) (a.map f).property.2 f.property.2

variable {A B : SetPre (theta n)} {i : NatMap A B} {r : A.obj (topGlobe n).obj}

theorem embedding (k : ActiveEmbedding i) (h : Fibre.Rigid A r)
    {p q : Labelled A r} (f : p ⟶ q) :
    ((transportAll (k.change r) h).functor.map f).val = f.val := by
  have u := (k.change r).rigid h
  let a := (transportAll (k.change r) h).functor
  exact u (a.obj p).data (a.obj q).data _ _ (a.map f).property.1
    f.property.1 (a.map f).property.2 ((k.operators p.data q.data _).mp f.property.2)

variable {N : SetPre (theta k)} {z : N.obj (topGlobe k).obj}

theorem compose_operators {M : SetPre (theta m)} {y : M.obj (topGlobe m).obj}
    (e : FibreChange (N := A) (M := M) r y) (d : FibreChange (N := M) (M := N) y z)
    (h : Fibre.Rigid A r) :
    (transportAll (e.trans d) h).functor =
      (transportAll e h).functor ⋙ (transportAll d (e.rigid h)).functor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Labelled.unique (d.rigid (e.rigid h)) _ _

end
end WeakUnits.Geometry.Subdivision
