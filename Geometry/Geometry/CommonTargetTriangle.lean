module
public import Geometry.FullPresentationTheorems

@[expose] public section

/-! # Compatibility of the specified comparison with a common full target -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

variable {U : Relative.{1,0}} {T K : SSet.{1}} [(weak E).IsMultiplicative]
variable {A : RelFun C E} {B : RelFun D E} {L : RelFun E C} {M : RelFun E D}
variable {I : RelFun E U} {u : original U ⟶ T} {R : Base U → Prop}

omit [(weak C).IsMultiplicative] in
theorem unit_over_target (d : Comparison B M) (I : RelFun E U)
    (a : IsLocalization (marked U) u) :
    Related (originalMap I ≫ u) (originalMap M ≫ originalMap B ≫ originalMap I ≫ u) := by
  let _ := a.target
  have h : Joyal.Marked.Inverts (marked E) (originalMap I ≫ u) :=
    fun z k => a.arrows _ (carries I z k)
  obtain ⟨r,e⟩ := (extends_quasi _).mp h
  have k := unit_on_nerve (F := M) (G := B) (isLocalization E) d.quasi.witness.counit
  have t := Joyal.related_post k r
  rw [e,Category.assoc,Category.assoc,e] at t
  exact t

omit [(weak C).IsMultiplicative] in
theorem common_triangle (d : Comparison B M) (a : IsLocalization (marked U) u)
    {c : original C ⟶ targetOf u R} {t : original D ⟶ targetOf u R}
    (v : c ≫ forgetProperty u R = originalMap (A.follow I) ≫ u)
    (w : t ≫ forgetProperty u R = originalMap (B.follow I) ≫ u) :
    Related c (originalMap (A.follow M) ≫ t) := by
  apply Joyal.Image.full_related (P := RepresentsProperty u R)
  change Related (c ≫ forgetProperty u R)
    ((originalMap (A.follow M) ≫ t) ≫ forgetProperty u R)
  rw [v,Category.assoc,w]
  exact Joyal.related_pre (unit_over_target d I a) (originalMap A)

omit [(weak C).IsMultiplicative] [(weak D).IsMultiplicative] [(weak E).IsMultiplicative] in
theorem compatible_triangle {c : original C ⟶ K} {t : original D ⟶ K}
    (h : IsLocalization (marked C) i) [K.Quasicategory]
    (d : Related c (originalMap F ≫ t)) (v : OverFunctor F i j p)
    {r : X ⟶ K} {s : Y ⟶ K} (l : Related (i ≫ r) c) (k : Related (j ≫ s) t) :
    Related r (p ≫ s) := by
  apply h.uniqueness
  have e := Joyal.related_post v s
  rw [Category.assoc,Category.assoc] at e
  exact (l.trans d).trans (e.trans (Joyal.related_pre k (originalMap F))).symm

end
end WeakUnits.Geometry.Localization
