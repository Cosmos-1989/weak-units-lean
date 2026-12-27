module
public import WeakUnits.DiscreteTarget
public import WeakUnits.FunctionHomotopy
public import WeakUnits.HomotopyClasses

@[expose] public section

/-! # Detecting simplicial homotopy types by Kan-valued mapping spaces -/
namespace WeakUnits.Pasting
open Theta.DiscreteTarget (bare point)
variable {X Y Z : Simp} {f : Map X Y} {g : Map Y Z}

namespace Functions

theorem pathMap {s t : (functions X Y).obj 0}
    (e : (functions X Y).cls s = (functions X Y).cls t) : Homotopic (bare s) (bare t) := by
  have w : Components.Path (functions X Y).edges s t := Quotient.exact e
  clear e
  induction w with
  | step a =>
    obtain ⟨d,rfl,rfl⟩ := a
    exact .step ⟨fun p u => d.app (p,u),fun u p v => d.natural u (p,v),fun _ => rfl,fun _ => rfl⟩
  | rev _ e => exact e.symm
  | concat _ _ e h => exact e.trans h

theorem mapPath {a b : Map X Y} (h : Homotopic a b) :
    (functions X Y).cls (point a) = (functions X Y).cls (point b) := by
  induction h with
  | step h =>
    let d : (functions X Y).obj 1 :=
      ⟨fun p => h.run p.1 p.2,fun u p => h.natural u p.1 p.2⟩
    exact Quotient.sound (Components.Path.step (G := (functions X Y).edges)
      ⟨d,Map.ext fun p => h.start p.1,Map.ext fun p => h.finish p.1⟩)
  | symm _ e => exact e.symm
  | trans _ _ e h => exact e.trans h

theorem detect (a : HEquiv (pre f X)) (b : HEquiv (pre f Y)) : HEquiv f := by
  obtain ⟨s,h⟩ := a.onto (point (identity X))
  have l : Homotopic (f.thenMap (bare s)) (identity X) := pathMap h
  exact ⟨bare s,l,pathMap (b.one (x := point ((bare s).thenMap f)) (y := point (identity Y))
    (mapPath (l.post f)))⟩

end Functions

/-- Equivalence of the spaces of maps into every Kan object. -/
def KanTest (f : Map X Y) : Prop := ∀ {K}, KanObject K → HEquiv (Functions.pre f K)

namespace KanTest

theorem of_equiv (h : HEquiv f) : KanTest f := fun _ => Functions.equiv h _
theorem of_extension (m : ∀ n, Function.Injective (@f.app n)) (v : Theta.VerticalTest f) :
    KanTest f := fun k => HEquiv.of_trivial (Functions.trivial k m v)
theorem comp (h : KanTest f) (p : KanTest g) : KanTest (f.thenMap g) :=
  fun k => (p k).comp (h k)
theorem cancel_left (h : KanTest f) (e : KanTest (f.thenMap g)) : KanTest g :=
  fun k => HEquiv.cancel_right (h k) (e k)
theorem cancel_right (p : KanTest g) (e : KanTest (f.thenMap g)) : KanTest f :=
  fun k => HEquiv.cancel_left (p k) (e k)
theorem detect (h : KanTest f) (x : KanObject X) (y : KanObject Y) : HEquiv f :=
  Functions.detect (h x) (h y)

end KanTest
end WeakUnits.Pasting
