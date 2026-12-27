module
public import Geometry.SubspaceCharts

@[expose] public section

/-! # Detecting points of a simplicial subobject on arbitrary charts -/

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

theorem map_map (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (q : Point k) :
    StdSimplex.map (f ≫ g) q = StdSimplex.map g (StdSimplex.map f q) :=
  StdSimplex.map_comp q f g

theorem represents_act (s : X.obj n) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (p : Point m) (z : space U.toSimp) :
    Represents U (face s f) p z ↔ Represents U s (StdSimplex.map f p) z := by
  constructor
  · rintro ⟨k,g,q,h,rfl,rfl⟩
    have e := face_comp s f g
    have d : U.has (face s (g ≫ f)) := e ▸ h
    exact ⟨_,_,_,d,map_map g f q,congrArg (fun a => atSimplex U.toSimp a q)
      (Subtype.ext e.symm)⟩
  intro h
  obtain ⟨k,g,q,v,e⟩ := supported p
  obtain ⟨d,w⟩ := lift_face h (g := g ≫ f) (fun i => Prism.positive f p (e i))
    ((map_map g f q).trans (congrArg (StdSimplex.map f) v))
  have u := face_comp s f g
  have c : U.has (face (face s f) g) := u.symm ▸ d
  refine ⟨_,g,q,c,v,?_⟩
  exact (congrArg (fun a => atSimplex U.toSimp a q) (Subtype.ext u)).trans w

/-- The indiscrete two-element space detects equality of predicates on
representatives. No separation hypothesis on a realization is needed. -/
def truth : TopCat := @TopCat.of Prop ⊤

def test (U : Pasting.Sub X) (z : space U.toSimp) : Pasting.Map X (singular truth) where
  app {n} s := (truth.toSSetObjEquiv (op ⦋n⦌)).symm
    ⟨fun p => Represents U s p z,continuous_top⟩
  natural f s := by
    apply (truth.toSSetObjEquiv _).injective
    ext p
    change Represents U (X.act f s) p z = Represents U s (StdSimplex.map (simplexHom f) p) z
    have d := represents_act s (simplexHom f) p z
    unfold face at d
    rw [operator_simplexHom] at d
    exact propext d

theorem test_value (z : space U.toSimp) (s : X.obj n) (p : Point n) :
    adj X truth (test U z) (atSimplex X s p) = Represents U s p z :=
  atSimplex_adj (test U z) s p

theorem test_inclusion (z : space U.toSimp) : adj X truth (test U z) (realize U.incl z) = True := by
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective z
  rw [atSimplex_map,test_value]
  exact propext (iff_true_intro (direct s.property p))

theorem image_iff (z : space U.toSimp) (s : X.obj n) (p : Point n) :
    realize U.incl z = atSimplex X s p ↔ Represents U s p z := by
  refine ⟨fun e => ?_,ambient⟩
  have h := test_inclusion z
  rw [e,test_value] at h
  exact of_eq_true h

theorem injective (U : Pasting.Sub X) : Function.Injective (realize U.incl) := by
  intro z w e
  obtain ⟨n,s,p,v⟩ := simplex_surjective (realize U.incl w)
  exact unique ((image_iff z s p).mp (e.trans v.symm)) ((image_iff w s p).mp v.symm)

theorem through_face {s : X.obj n} {p : Point n} {f : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ∀ i, p.weights (f i) ≠ 0) {q : Point m} (d : StdSimplex.map f q = p) :
    atSimplex X s p ∈ Set.range (realize U.incl) ↔ U.has (face s f) := by
  constructor
  · rintro ⟨z,e⟩
    exact (lift_face ((image_iff _ _ _).mp e) h d).choose
  intro c
  exact ⟨atSimplex U.toSimp (part _ c) q,ambient ⟨_,_,_,c,d,rfl⟩⟩

end SupportChart

end
end WeakUnits.Geometry
