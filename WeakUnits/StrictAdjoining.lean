module
public import WeakUnits.CoreflectionMaps
public import WeakUnits.FreeGlobularTest

@[expose] public section

/-! # Adjoining generators by a universal property of strict functors -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
open DimensionChange
variable {P : Tests V n} {M : SetPre (theta n)}
variable {w : (theta n).Obj} {I : Type}

/-- Only strict functors, composition, and face maps in the underlying
category occur in the extension property. -/
structure Adjoins (P : Tests V n) (d : GlobeFaces (Support.thetaSystem n) z w)
    (l : V.Hom X Y) (t : I → V.Hom (P.shape w) Y) (a : I → Bool → V.Hom (P.shape z) X) :
    Prop where
  sides : ∀ i e, V.mul (P.on (d.face e)) (t i) = V.mul (a i e) l
  universal : ∀ {T : V.Obj} (p : V.Hom X T) (b : I → V.Hom (P.shape w) T),
    (∀ i e, V.mul (P.on (d.face e)) (b i) = V.mul (a i e) p) →
    ∃ q : V.Hom Y T, V.mul l q = p ∧ (∀ i, V.mul (t i) q = b i) ∧
      ∀ r : V.Hom Y T, V.mul l r = p → (∀ i, V.mul (t i) r = b i) → r = q

variable {d : GlobeFaces (Support.thetaSystem n) z w}
    {l : V.Hom X Y} {t : I → V.Hom (P.shape w) Y} {a : I → Bool → V.Hom (P.shape z) X}

theorem map_mul (P : Tests V n) (l : V.Hom X Y) (r : V.Hom Y Z) :
    (P.map l).seq (P.map r) = P.map (V.mul l r) := NatMap.ext fun s => V.assoc s l r

theorem adjoins_of_free (h : P.ForFaces z w) (k : GlobularTest.Free d (P.map l) t a) :
    P.Adjoins d l t a := by
  refine ⟨k.sides,?_⟩
  intro T p b side
  obtain ⟨q,e,u,one⟩ := (GlobularTest.free_iff.mp k).universal (h.strict T) (P.map p) b side
  obtain ⟨f,rfl⟩ := h.full q
  refine ⟨f,h.faithful ((P.map_mul l f).symm.trans e),u,?_⟩
  intro g a' b'
  exact h.faithful (one (P.map g) ((P.map_mul _ _).trans (congrArg P.map a')) b')

theorem Adjoins.free (v : P.Adjoins d l t a) (h : P.ForFaces z w) :
    GlobularTest.Free d (P.map l) t a := by
  refine GlobularTest.free_iff.mpr ⟨h.strict Y,v.sides,?_⟩
  intro K k p b side
  obtain ⟨r,j,m⟩ := h.reflect K k
  obtain ⟨f,rfl⟩ := r.onto h p
  obtain ⟨c,e⟩ := r.through_generators m b
  obtain ⟨q,g,u,uniq⟩ := v.universal f c (fun i s =>
    r.parallel j _ _ _ _ ((congrArg (K.res (d.face s)) (e i)).trans (side i s)))
  refine ⟨r.image q,(r.seq l q).trans (congrArg r.image g),
    fun i => (congrArg r.eval (u i)).trans (e i),?_⟩
  intro s hl ht
  obtain ⟨v',rfl⟩ := r.onto h s
  exact congrArg r.image (uniq v' (r.injective h ((r.seq _ _).symm.trans hl))
    fun i => m.1 ((ht i).trans (e i).symm))

theorem adjoins_iff (h : P.ForFaces z w) :
    P.Adjoins d l t a ↔ GlobularTest.Free d (P.map l) t a :=
  ⟨fun v => v.free h,adjoins_of_free h⟩

end Tests
end
end WeakUnits.StrictTower
