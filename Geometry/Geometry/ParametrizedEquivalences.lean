module
public import Geometry.UnderlyingQuasicategory
public import Geometry.FunctorTests
public import WeakUnits.SingleHomotopy

@[expose] public section

/-! # Categorical equivalences before passing to the homotopy category -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Underlying
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)
open Large (encode decode)
open Rezk.Kan.CSS (row)
open MG.Inner (horn)
variable {i : Fin (n+1)} {K L : SSet.{1}} {A B : Diagram.{1}}
open MonoidalCategory
open SimplicialHo (interval atBit Inverses Related Categorical)

def byMap (f : Tamsamani.Hom X Y) (K : SSet.{1}) :
    parameter (write X) K ⟶ parameter (write Y) K :=
  Functor.whiskerRight (induced f) (coyoneda.obj (op K))

theorem byMap_comp (f : Tamsamani.Hom X Y) (g : Tamsamani.Hom Y Z) (K : SSet.{1}) :
    byMap (f.comp g) K = byMap f K ≫ byMap g K := rfl

theorem byMap_id (X : Space.{1} 1) (K : SSet.{1}) :
    byMap (Tamsamani.Hom.id X) K = 𝟙 _ := rfl

def decorate (X : Space.{1} 1) (K : SSet.{1}) :
    interval ⊗ parameter (write X) K ⟶ parameter (write (prod CSS.walking X)) K where
  app p := ↾fun x => {
    app k := ↾fun t => (x.1.down,x.2.app k t)
    naturality k l s := by
      apply ConcreteCategory.hom_ext
      intro t
      apply Prod.ext
      · rfl
      change x.2.app l (K.map s t) = ((write X).obj p).map s (x.2.app k t)
      exact ConcreteCategory.congr_hom (x.2.naturality s) t }
  naturality p q a := by
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro t
    rfl

theorem byMap_related {f g : Tamsamani.Hom X Y} (d : Fibrant Y) (h : Homotopic f g)
    (K : SSet.{1}) : Related (byMap f K) (byMap g K) := by
  obtain ⟨w,rfl,rfl⟩ := h.walking d
  exact ⟨decorate X K ≫ byMap w K,rfl,rfl⟩

theorem byMap_inverses {f : Tamsamani.Hom X Y} {g : Tamsamani.Hom Y X}
    (d : Fibrant X) (e : Fibrant Y)
    (l : Homotopic (Tamsamani.Hom.id X) (f.comp g))
    (r : Homotopic (Tamsamani.Hom.id Y) (g.comp f)) (K : SSet.{1}) :
    Inverses (byMap f K) (byMap g K) :=
  ⟨byMap_related d l K,byMap_related e r K⟩

def horizontalFamily (w : Tamsamani.Hom (prod CSS.walking X) Y) :
    interval ⊗ Ho.horizontal X ⟶ Ho.horizontal Y where
  app p := ↾fun x => w.app (p := (p.unop.len,())) (k := 0) (x.1.down,x.2)
  naturality p q a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact w.nat (p := (q.unop.len,())) (q := (p.unop.len,())) (delta a.unop,()) (Delta.ident 0)
      (x.1.down,x.2)

theorem related {f g : Tamsamani.Hom X Y} (d : Fibrant Y) (h : Homotopic f g) :
    Related (Ho.horizontalMap f) (Ho.horizontalMap g) := by
  obtain ⟨w,rfl,rfl⟩ := h.walking d
  exact ⟨horizontalFamily w,rfl,rfl⟩

theorem inverses {f : Tamsamani.Hom X Y} {g : Tamsamani.Hom Y X}
    (d : Fibrant X) (e : Fibrant Y)
    (l : Homotopic (Tamsamani.Hom.id X) (f.comp g))
    (r : Homotopic (Tamsamani.Hom.id Y) (g.comp f)) :
    Inverses (Ho.horizontalMap f) (Ho.horizontalMap g) :=
  ⟨related d l,related e r⟩

theorem categorical {f : Tamsamani.Hom X Y} (d : CSS.Complete X)
    (e : CSS.Complete Y) (v : Invertible f) :
    Categorical (Ho.horizontalMap f) := by
  obtain ⟨_,l,r⟩ := v
  exact (inverses d.fibrant e.fibrant l r).categorical

end Underlying
end
end WeakUnits.Geometry.Bisimplicial
