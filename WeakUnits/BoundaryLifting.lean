module
public import WeakUnits.BoundarySections

@[expose] public section

/-! # The simplex boundary criterion for trivial fibrations -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Skeleta
variable {p : Map X Y} {i : Below U V}

def BoundaryLifts (p : Map X Y) := ∀ n, Lifts p (attachBoundary n)

variable (i) (a : PartialMap U X) (b : PartialMap V Y)

def equation (p : Map X Y) (a : PartialMap U X) (b : PartialMap V Y) :
    Constraint V.toSimp X :=
  fun t v => p.app v = b.val t.val t.property ∧ ∀ h, v = a.val t.val h

def over (b : PartialMap V Y) (t : V.toSimp.obj n) :
    PartialMap (full (simplex n)) Y where
  val u _ := b.val _ (V.stable u t.property)
  natural u v _ := (b.val_eq _ _ (K.comp u v t.val).symm).trans (b.natural u _ _)

theorem solvable (e : a.post p = b.restr i) (k : BoundaryLifts p) :
    Solvable (equation p a b) := by
  intro n t q h
  by_cases d : U.has t.val
  · let u : U.toSimp.obj n := ⟨t.val,d⟩
    exact ⟨over a u,PartialMap.ext fun v g => ((h v g).2 _).symm,fun v =>
      ⟨val_eq e _ _,fun _ => rfl⟩⟩
  obtain ⟨z,w,r⟩ := k n q (over b t) (PartialMap.ext fun u v => (h u v).1)
  refine ⟨z,w,fun u => ⟨val_eq r u trivial,?_⟩⟩
  intro g
  have y : (boundary n).has u := by
    rintro ⟨s,l⟩
    apply d
    have j : K.act s (K.act u t.val) = t.val :=
      (K.comp s _ _).trans ((congrArg (fun w => K.act w t.val) l).trans (K.ident _))
    exact j ▸ U.stable s g
  exact (val_eq w u y).trans ((h u y).2 g)

theorem trivial_iff : TrivialFibration p ↔ BoundaryLifts p := by
  refine ⟨fun h n => h _,?_⟩
  intro k K U V i a b e
  obtain ⟨d,h⟩ := sections (solvable i a b e k)
  exact ⟨⟨fun t w => d.app ⟨t,w⟩,fun u t w => d.natural u ⟨t,w⟩⟩,
    PartialMap.ext fun t w => (h ⟨t,i t w⟩).2 w,PartialMap.ext fun t w => (h ⟨t,w⟩).1⟩

end Skeleta
end WeakUnits.Pasting
