module
public import WeakUnits.ChainSegments
public import WeakUnits.LocalizationFactorization

@[expose] public section

/-! # Strict commutation with the original arrow map for an arbitrary presentation -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {A B : Relative.{1,0}} {a b : A.Obj} {n k m : Nat}

variable {Z : Space.{1} 1} {f : Hom (ordinary A) Z}

theorem strict_extension (h : Ids A) (d : CSS.Complete Z) (w : InvertsMarks f) :
    ∃ g : Hom (CSS.presentation A) Z, (localize h).comp g = f := by
  let x := land (name f) (U := selected (marks A) Z) (fun _ y k _ => w y k)
  obtain ⟨s,e⟩ := section_of_lifts (localization h d).lifts
  have a : (x.comp s).comp (localizedPre h Z) = x := Hom.ext fun t => e (x.app t)
  exact ⟨value (x.comp s),congrArg value
    (congrArg (fun v => Hom.comp v (incl (selected (marks A) Z))) a)⟩

theorem strict_comparison (h : Ids A) (v : Presents f) :
    ∃ g : Hom (CSS.presentation A) Z, (localize h).comp g = f ∧ Invertible g := by
  obtain ⟨g,e⟩ := strict_extension h v.complete v.arrows
  exact ⟨g,e,unique (presents h) v (e ▸ Homotopic.refl _)⟩

def comparisonMap (h : Ids A) (v : Presents f) := (strict_comparison h v).choose

theorem comparison_square (h : Ids A) (v : Presents f) :
    (localize h).comp (comparisonMap h v) = f := (strict_comparison h v).choose_spec.1

theorem comparison_equivalence (h : Ids A) (v : Presents f) :
    Invertible (comparisonMap h v) := (strict_comparison h v).choose_spec.2

theorem comparison_vertex (h : Ids A) (v : Presents f) (x : A.Obj) :
    (comparisonMap h v).app (objectOf h x) = f.app (p := obj) (k := 0) (objectChain A x) :=
  app_eq (comparison_square h v) _

def atObjects (h : Ids A) (v : Presents f) (x y : A.Obj) :
    Hom (maps h x y) (fixedHom Z (f.app (p := obj) (k := 0) (objectChain A x))
      (f.app (p := obj) (k := 0) (objectChain A y))) :=
  matched (comparisonMap h v) (comparison_vertex h v x) (comparison_vertex h v y)

theorem atObjects_equivalence (h : Ids A) (v : Presents f) (x y : A.Obj) :
    Invertible (atObjects h v x y) :=
  matched_equivalence (dk (CSS.isComplete A) v.complete (comparison_equivalence h v)) _ _

end
end WeakUnits.Rezk.Kan.MG
