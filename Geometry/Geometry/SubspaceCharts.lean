module
public import Geometry.WeightedFaces

@[expose] public section

/-! # The subspace represented on a simplex and its restrictions -/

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

abbrev face (s : X.obj n) (f : ⦋m⦌ ⟶ ⦋n⦌) : X.obj m := X.act (operator f) s

theorem face_id (s : X.obj n) : face s (𝟙 ⦋n⦌) = s := X.ident s

theorem face_comp (s : X.obj n) (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋k⦌ ⟶ ⦋m⦌) :
    face (face s f) g = face s (g ≫ f) := by
  unfold face
  rw [X.comp,operator_comp]

theorem face_point (s : X.obj n) (f : ⦋m⦌ ⟶ ⦋n⦌) (p : Point m) :
    atSimplex X (face s f) p = atSimplex X s (StdSimplex.map f p) := by
  unfold face
  rw [atSimplex_act,simplexHom_operator]

abbrev part (s : X.obj n) (h : U.has s) : U.toSimp.obj n := ⟨s,h⟩

theorem part_act {s : X.obj n} (h : U.has s) {t : X.obj m} (g : U.has t)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (e : face s f = t) (p : Point m) :
    atSimplex U.toSimp (part t g) p =
      atSimplex U.toSimp (part s h) (StdSimplex.map f p) := by
  have eq : face (part s h) f = part t g := Subtype.ext e
  rw [← face_point,eq]

/-- Representation of a point by a simplex of U over the given simplex. -/
def Represents (U : Pasting.Sub X) (s : X.obj n) (p : Point n) (z : space U.toSimp) : Prop :=
  ∃ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) (q : Point m) (h : U.has (face s f)),
    StdSimplex.map f q = p ∧ atSimplex U.toSimp (part _ h) q = z

variable {s : X.obj n} {p : Point n} {z : space U.toSimp}

theorem direct (h : U.has s) (p : Point n) :
    Represents U s p (atSimplex U.toSimp (part s h) p) := by
  have u : U.has (face s (𝟙 ⦋n⦌)) := (face_id s).symm ▸ h
  refine ⟨n,𝟙 _,p,u,StdSimplex.map_id p,?_⟩
  exact congrArg (fun a => atSimplex U.toSimp a p) (Subtype.ext (face_id s))

theorem ambient (e : Represents U s p z) : realize U.incl z = atSimplex X s p := by
  obtain ⟨_,f,q,h,rfl,rfl⟩ := e
  rw [atSimplex_map]
  exact face_point s f q

/-- The indexing set can be reduced to the finitely many endomorphisms
of the given simplex, including for degenerate representatives. -/
theorem normalize (e : Represents U s p z) :
    ∃ (a : ⦋n⦌ ⟶ ⦋n⦌) (h : U.has (face s a)),
      Fixes a p ∧ atSimplex U.toSimp (part _ h) p = z := by
  obtain ⟨m,f,q,h,rfl,rfl⟩ := e
  obtain ⟨r,u⟩ := inverse f
  have e : f ≫ r ≫ f = f := by ext i; exact congrArg Fin.val (u i)
  have v : U.has (face s (r ≫ f)) := by
    rw [← face_comp]
    exact U.stable _ h
  refine ⟨_,v,fixes_image u q,?_⟩
  exact (part_act v h f (by rw [face_comp,e]) q).symm

theorem lift_face (e : Represents U s p z) {g : ⦋k⦌ ⟶ ⦋n⦌}
    (hg : ∀ i, p.weights (g i) ≠ 0) {q : Point k} (v : StdSimplex.map g q = p) :
    ∃ h : U.has (face s g), atSimplex U.toSimp (part _ h) q = z := by
  obtain ⟨a,h,k,d⟩ := normalize e
  have b : face (face s a) g = face s g := by rw [face_comp,fixes_face k hg]
  have c : U.has (face s g) := b ▸ U.stable (operator g) h
  refine ⟨c,?_⟩
  rw [part_act h c g b,v,d]

theorem unique (e : Represents U s p z) {w : space U.toSimp} (d : Represents U s p w) :
    z = w := by
  obtain ⟨m,f,q,v,h⟩ := supported p
  obtain ⟨_,u⟩ := lift_face e h v
  obtain ⟨_,t⟩ := lift_face d h v
  exact u.symm.trans t

end SupportChart

end
end WeakUnits.Geometry
