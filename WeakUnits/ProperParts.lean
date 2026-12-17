module
public import WeakUnits.SiteAttachment
public import WeakUnits.ThetaSupport

@[expose] public section

/-!
# Proper embedded subpastings and Segal cores

We prove the proper-part lemma by attaching inert subshapes in increasing
size. This avoids replacing a union of presheaves by a homotopy colimit.
The attaching subobject consists of all sections missing some part of
their support. No condition of injectivity is imposed on a section.
-/
namespace WeakUnits.Theta.Support
open Site
variable {C : Cat} (S : Support C) {x y z : C.Obj}

noncomputable def core (z : C.Obj) : Part (yo (C := C) z) where
  has f := S.globe (S.image f)
  stable f g h := by
    obtain ⟨_,e,_⟩ := S.pre f g
    exact S.subglobe e h

noncomputable def proper (z : C.Obj) : Part (yo (C := C) z) where
  has f := S.size (S.image f) < S.size z
  stable f _ h := Nat.lt_of_le_of_lt (S.pre_le f _) h

theorem proper_iff (f : C.hom x z) : (S.proper z).has f ↔ ¬ S.active f := by
  rw [S.active_iff]
  change S.size (S.image f) < S.size z ↔ _
  have := S.image_le f
  omega

theorem core_below (ng : ¬ S.globe z) : Below (S.core z) (S.proper z) := by
  intro x f h
  apply (S.proper_iff f).mpr
  intro a
  have e := (S.rigid (S.spec f).2.1 ((S.active_iff f).mp a)).1
  exact ng (e ▸ (show S.globe (S.image f) from h))

noncomputable def stage (z : C.Obj) (n : Nat) : Part (yo (C := C) z) where
  has f := (S.core z).has f ∨ S.size (S.image f) < n
  stable f g h := Or.imp ((S.core z).stable f (s := g))
    (fun e => Nat.lt_of_le_of_lt (S.pre_le f g) e) h

theorem start (z : C.Obj) : S.stage z 0 = S.core z :=
  Part.ext fun _ => ⟨fun h => Or.elim h id (fun e => False.elim (Nat.not_lt_zero _ e)),Or.inl⟩

theorem finish (ng : ¬ S.globe z) : S.stage z (S.size z) = S.proper z :=
  Part.ext fun f => ⟨fun h => Or.elim h (S.core_below ng f) id,Or.inr⟩

/-- A nonglobular subpasting of specified size. -/
structure Piece (z : C.Obj) (n : Nat) where
  src : C.Obj
  inc : C.hom src z
  emb : S.inert inc
  rank : S.size src = n
  ng : ¬ S.globe src

namespace Piece
variable {S} {n : Nat} (p : S.Piece z n)

def chart : NatMap (yo (C := C) p.src) (yo (C := C) z) where
  app f := C.mul f p.inc
  natural f g := C.assoc f g p.inc

theorem boundary (f : C.hom x p.src) :
    (S.stage z n).has (p.chart.app f) ↔ (S.proper p.src).has f := by
  change (S.globe (S.image (C.mul f p.inc)) ∨ S.size (S.image (C.mul f p.inc)) < n) ↔ _
  simp only [(S.post_inert f p.emb).1,← p.rank]
  exact ⟨fun h => Or.elim h (S.core_below p.ng f) id,Or.inr⟩

theorem unique (q : S.Piece z n) (f : C.hom x p.src) (g : C.hom x q.src)
    (hf : ¬ (S.proper p.src).has f) (hg : ¬ (S.proper q.src).has g)
    (e : p.chart.app f = q.chart.app g) :
    (⟨p,f⟩ : Σ i : S.Piece z n, C.hom x i.src) = ⟨q,g⟩ := by
  have a := Classical.byContradiction (fun h => hf ((S.proper_iff f).mpr h))
  have b := Classical.byContradiction (fun h => hg ((S.proper_iff g).mpr h))
  obtain ⟨eq,ef,ei⟩ := S.unique a p.emb b q.emb e
  cases p
  cases q
  dsimp only at *
  subst_vars
  rfl

end Piece

noncomputable def attach (z : C.Obj) (n : Nat) :
    Attachment (S.stage z n) (S.stage z (n+1))
      (fun p : S.Piece z n => yo (C := C) p.src) (fun p => S.proper p.src) where
  atCell p := p.chart
  old _ h := Or.imp_right Nat.lt_succ_of_lt h
  land p f := by
    right
    change S.size (S.image (C.mul f p.inc)) < n+1
    simp only [(S.post_inert f p.emb).1,← p.rank]
    exact Nat.lt_succ_of_le (S.image_le f)
  boundary p f := p.boundary f
  cover := by
    intro x f hi lo
    have ng : ¬ S.globe (S.image f) := fun e => lo (Or.inl e)
    have bound : S.size (S.image f) < n+1 := Or.resolve_left hi ng
    have notSmall : ¬ S.size (S.image f) < n := fun e => lo (Or.inr e)
    have rank : S.size (S.image f) = n := by omega
    exact ⟨⟨_,S.embed f,(S.spec f).2.1,rank,ng⟩,S.principal f,(S.spec f).2.2⟩
  separate p q := p.unique q

/-- All core inclusions satisfy the vertical lifting test. -/
def Segal (T : Pre C) : Prop := ∀ z, Exact T (S.core z) (full _)

/-- Lemma 5.1. All proper-part inclusions of nonglobes pass every
vertical test into a fibrant Segal target. -/
theorem proper_parts {T : Pre C} (fib : Cylinders T) (segal : S.Segal T)
    (ng : ¬ S.globe z) : Exact T (S.proper z) (full _) := by
  have every (n : Nat) : ∀ x, Exact T (S.core x) (S.stage x n) := by
    induction n with
    | zero =>
      intro x
      rw [S.start]
      exact Exact.refl _ _
    | succ n ih =>
      intro x
      refine (ih x).trans ((S.attach x n).exact ?_)
      intro p
      have h := ih p.src
      simp only [← p.rank,S.finish p.ng] at h
      exact Exact.cancel fib (top _) h (segal p.src)
  have h := every (S.size z) z
  rw [S.finish ng] at h
  exact Exact.cancel fib (top _) h (segal z)

end WeakUnits.Theta.Support
