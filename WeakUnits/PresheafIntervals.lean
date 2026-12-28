module
public import WeakUnits.HomotopyChange
public import WeakUnits.KanMappingSpaces
public import WeakUnits.ObjectPairCoverage

@[expose] public section

/-! # A single simultaneous homotopy out of a presheaf -/

namespace WeakUnits.Theta.Direct
open Site Positive
noncomputable section

/-- A single cylinder homotopy, natural in every shape. -/
def Interval {C : Cat} {X Y : Pre C} (p q : Transform X Y) :=
  ∃ H : ∀ x, Pasting.Homotopy (p.val x) (q.val x),
    ∀ {x y m} (f : C.hom x y) (t : (X.obj y).obj m) (u : Pasting.Arrow m 1),
      (H x).run ((X.act f).app t) u = (Y.act f).app ((H y).run t u)

namespace Interval
variable {C : Cat} {X Y : Pre C} {p q : Transform X Y}

theorem component (h : Interval p q) (x : C.Obj) :
    Pasting.Homotopic (p.val x) (q.val x) := by
  obtain ⟨H,_⟩ := h
  exact .step (H x)

theorem related (h : Interval p q) : Related p q := by
  obtain ⟨H,n⟩ := h
  let w : (X.maps Y).obj 1 :=
    { val x := ⟨fun t => (H x).run t.1 t.2, fun u t => (H x).natural u t.1 t.2⟩
      natural f t := n f t.1 t.2 }
  exact Quotient.sound (Components.Path.step (G := (X.maps Y).edges)
    ⟨w,Transform.ext fun x _ t => (H x).start t.1,Transform.ext fun x _ t => (H x).finish t.1⟩)

theorem of_related (k : InjectiveFibrant Y) (h : Related p q) : Interval p q := by
  obtain ⟨w,a,b⟩ := Indexed.Stage₀.connected (Entire.mapping_kan X k) h
  have i : Transform.forget (Pasting.Arc.atEnd w 0) = p := congrArg Transform.forget a
  have j : Transform.forget (Pasting.Arc.atEnd w 1) = q := congrArg Transform.forget b
  rw [← i,← j]
  exact ⟨fun x => ⟨fun t u => (w.val x).app (t,u),fun v t u => (w.val x).natural v (t,u),
    fun _ => rfl,fun _ => rfl⟩,fun f t u => w.natural f (t,u)⟩

theorem iff_related (k : InjectiveFibrant Y) : Interval p q ↔ Related p q :=
  ⟨related,of_related k⟩

end Interval

end
end WeakUnits.Theta.Direct
