module
public import WeakUnits.DiscreteTarget
public import WeakUnits.SmallKanDetection
public import WeakUnits.SaturatedSquare

@[expose] public section

/-! # A weak equivalence induces a bijection of components without any Kan hypothesis -/
namespace WeakUnits.Pasting
noncomputable section
variable {A B X Y : Simp} {f : Map X Y} {g : Map A B} {S : Sub X} {T : Sub Y} {n m : Nat}

namespace KanTest
open Theta.DiscreteTarget (point bare atPoint rigid)
variable {D : Type} (h : KanTest f)
include h

theorem extends_discrete (b : Map X (discrete D)) :
    ∃ a, f.thenMap a = b := by
  obtain ⟨t,e⟩ := (h (discrete_kan D)).onto (point b)
  let a := f.thenMap (bare t)
  have l (x : X.obj 0) : a.app x = b.app x := by
    have r := (atPoint (Y := discrete D) x).connected (Quotient.exact e)
    change t.app (f.app (X.constant x 0),Arrow.ident 0) = b.app (X.constant x 0) at r
    rw [← show Arrow.drop 0 = Arrow.ident 0 from Arrow.zero] at r
    rw [X.constant_zero] at r
    exact r
  exact ⟨bare t,Map.ext fun x => (a.natural (Arrow.pick 0) x).symm.trans
    ((l _).trans (b.natural (Arrow.pick 0) x))⟩

theorem determines_discrete {a b : Map Y (discrete D)}
    (e : f.thenMap a = f.thenMap b) : a = b :=
  rigid ((h (discrete_kan D)).one (congrArg (functions X (discrete D)).cls (congrArg point e)))

theorem one {x y : X.obj 0} (e : Y.cls (f.app x) = Y.cls (f.app y)) :
    X.cls x = X.cls y := by
  obtain ⟨a,w⟩ := h.extends_discrete X.quotient
  have z : (f.thenMap a).app x = (f.thenMap a).app y := a.connected (Quotient.exact e)
  rw [w,X.quotient_zero,X.quotient_zero] at z
  exact z

theorem onto (y : Y.obj 0) : ∃ x, Y.cls (f.app x) = Y.cls y := by
  let a : Map Y (discrete Prop) := ⟨fun _ => True,fun _ _ => rfl⟩
  let b : Map Y (discrete Prop) :=
    ⟨fun t => f.saturation.has t,fun u t => propext
      ⟨fun ⟨c,d⟩ => ⟨c,d.trans (Y.quotient.natural u t)⟩,f.saturation.stable u⟩⟩
  have d : a = b := h.determines_discrete (Map.ext fun x =>
    propext ⟨fun _ => f.sat x,fun _ => trivial⟩)
  have r : b.app y := (show (a.app y : Prop) = b.app y from congrArg (fun g => g.app y) d).mp trivial
  exact ComponentsOf.image_zero.mp r

end KanTest

end
end WeakUnits.Pasting
