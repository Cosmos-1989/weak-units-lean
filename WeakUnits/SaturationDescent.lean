module
public import WeakUnits.CartesianCover
public import WeakUnits.SaturationEquivalence
public import WeakUnits.ObjectDescent

@[expose] public section

/-! # Reflection of saturated images and descent of the completeness test -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace BaseChange
open Arc (atEnd)
open ComponentsOf (image_zero)
variable {p : Map X Y} {q : Map A B} {i : Map X A} {j : Map Y B}

open Degeneracy (project test_iff)
open ComponentsOf (move_image)
variable {d : Map Y X} {e : Map B A}
  (s : Pull p q i j)
  (l : ∀ {n} (y : Y.obj n), p.app (d.app y) = y)
  (r : ∀ {n} (y : B.obj n), q.app (e.app y) = y)
  (u : ∀ {n} (y : Y.obj n), i.app (d.app y) = e.app (j.app y))

include s l r u
theorem at_unit {x : X.obj n} {b : B.obj n} (w : i.app x = e.app b) :
    d.app (p.app x) = x := by
  have t : j.app (p.app x) = b := (s.square x).symm.trans
    ((congrArg q.app w).trans (r _))
  exact s.one ((u _).trans ((congrArg e.app t).trans w.symm)) (l _)

theorem reflects (k : KanFibration i) (a : KanObject A) {x : X.obj n}
    (h : e.saturation.has (i.app x)) : d.saturation.has x := by
  let v : Arrow 0 n := Arrow.pick 0
  have h' : e.saturation.has (i.app (X.act v x)) :=
    (congrArg e.saturation.has (i.natural v x)).mpr (e.saturation.stable v h)
  obtain ⟨b,t,left,right⟩ := Theta.Marks.path a h'
  obtain ⟨w,y,z⟩ := Arc.lift k t 0 _ left.symm
  have b₁ := at_unit s l r u ((Arc.natural i w 1).trans
    ((congrArg (fun t => atEnd t 1) z).trans right))
  apply d.reflects v
  exact image_zero.mpr ⟨_,(congrArg X.cls b₁).trans
    ((Arc.same w).symm.trans (congrArg X.cls y))⟩

theorem restrict (k : KanFibration i) (a : KanObject A) :
    Pull (project d p) (project e q) (ComponentsOf.cut i (move_image u)) j := by
  refine ⟨fun _ => s.square _,?_,fun h g => Subtype.ext (s.one (congrArg Subtype.val h) g)⟩
  intro n t y z
  obtain ⟨x,w,h⟩ := s.lift t.val y z
  exact ⟨⟨x,reflects s l r u k a
    ((congrArg e.saturation.has w).mpr t.property)⟩,Subtype.ext w,h⟩

theorem descend (k : KanFibration i) (a : KanObject A) (v : Covers j)
    (w : KanFibration p) (t : Vertical.Anodyne (inside d.range d.saturation)) :
    Vertical.Anodyne (inside e.range e.saturation) := by
  intro R B V z
  exact Degeneracy.test_of_trivial r ((restrict s l r u k a).descent v
    ((test_iff l w).mp t)) z
end BaseChange
end WeakUnits.Pasting
