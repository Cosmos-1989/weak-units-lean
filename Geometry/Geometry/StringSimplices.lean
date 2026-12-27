module
public import Geometry.ProductGrids

@[expose] public section

/-! # Relative grids are exactly the simplices of the nerve of weak strings -/

namespace WeakUnits.Geometry.Strings
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
universe u v
variable {C D : Ordinary.Relative.{u,v}} {m n k l : ℕ}

open CutMaps.Nerve (ordinal)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

abbrev Simplex (C : Ordinary.Relative.{u,v}) [(weak C).IsMultiplicative] (n k : ℕ) :=
  ComposableArrows (Diagrams C k) n

def encode (x : Tableau C n k) : Simplex C n k where
  obj a := ⟨(Functor.curry.obj (grid x)).obj a⟩
  map f := ⟨(Functor.curry.obj (grid x)).map f,grid_vertical x f⟩
  map_id a := WideSubcategory.hom_ext _ ((Functor.curry.obj (grid x)).map_id a)
  map_comp f g := WideSubcategory.hom_ext _ ((Functor.curry.obj (grid x)).map_comp f g)

def flatten (x : Simplex C n k) : Diagram C n k :=
  Functor.uncurry.obj (x ⋙ includeAll C k)

theorem flatten_vertical (x : Simplex C n k) : vertical (flatten x) := by
  unfold vertical flatten
  rw [Functor.curry_obj_uncurry_obj]
  exact fun _ _ f i => (x.map f).property i

def decode (x : Simplex C n k) : Tableau C n k :=
  table (flatten x) (flatten_vertical x)

theorem decode_encode (x : Tableau C n k) : decode (encode x) = x := by
  apply grid_injective
  rw [decode,grid_table]
  exact Functor.uncurry_obj_curry_obj (grid x)

theorem forget_injective {x y : Simplex C n k} (e : x ⋙ includeAll C k = y ⋙ includeAll C k) :
    x = y := by
  have u (a : Fin (n+1)) : x.obj a = y.obj a := by
    apply WideSubcategory.ext
    exact Functor.congr_obj e a
  refine CategoryTheory.Functor.ext u ?_
  intro i j f
  have : (includeAll C k).Faithful := by unfold includeAll; infer_instance
  apply (includeAll C k).map_injective
  rw [Functor.map_comp,Functor.map_comp,eqToHom_map,eqToHom_map]
  exact Functor.congr_hom e f

theorem encode_decode (x : Simplex C n k) : encode (decode x) = x := by
  apply forget_injective
  change Functor.curry.obj (grid (decode x)) = _
  rw [decode,grid_table]
  exact Functor.curry_obj_uncurry_obj _

def correspondence : Tableau C n k ≃ Simplex C n k :=
  ⟨encode,decode,decode_encode,encode_decode⟩

theorem on_functors (F : Ordinary.RelFun C D) (x : Tableau C n k) :
    encode (Rezk.send F x) = encode x ⋙ send F k :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

end
end WeakUnits.Geometry.Strings
