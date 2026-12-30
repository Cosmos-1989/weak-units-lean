module
public import WeakUnits.VerticalLifting
public import WeakUnits.VerticalInclusion
public import WeakUnits.AnchorLifting
public import WeakUnits.BoundaryFillers

@[expose] public section

/-! # Deformation of a trivial inclusion over a common base -/
namespace WeakUnits.Pasting.Fillers
open Track Arc
variable {X Y Z K : Simp} {p : Map X Z} {q : Map Y Z} {i : Map X Y}
    {U : Sub K} {l : PartialMap U X} {r : PartialMap (full K) Z}
namespace OverInclusion

/-- The homotopy is fixed on the smaller object and projects to a
stationary homotopy on the base. -/
structure Retraction (i : Map X Y) (p : Map X Z) (q : Map Y Z) where
  back : Map Y X
  left : ∀ {n} (x : X.obj n), back.app (i.app x) = x
  fixed : ∀ {n} (y : Y.obj n), p.app (back.app y) = q.app y
  deform : Homotopy (back.thenMap i) (identity Y)
  rel : ∀ {n} (x : X.obj n) t, deform.run (i.app x) t = i.app x
  base : ∀ {n} (y : Y.obj n) t, q.app (deform.run y t) = q.app y

theorem retract (m : ∀ n, Function.Injective (@i.app n)) (e : HEquiv i)
    (k : KanFibration p) (h : KanFibration q)
    (w : ∀ {n} (x : X.obj n), q.app (i.app x) = p.app x) :
    Nonempty (Retraction i p q) := by
  have v : Theta.VerticalTest i := e.vertical m
  obtain ⟨j,a,b⟩ := k.lift_monic m v (identity X) q (Map.ext fun x => (w x).symm)
  have left {n} (x : X.obj n) : j.app (i.app x) = x := congrArg (fun f => Map.app f x) a
  have base {n} (y : Y.obj n) : p.app (j.app y) = q.app y := congrArg (fun f => Map.app f y) b
  obtain ⟨s,u,l,r,d⟩ := lift_both h (inc i.range) (Boxes.total v)
    (cylinder (onSub (identity Y) i.range)) (j.thenMap i).partial (identity Y).partial
    (cylinder q.partial) (PartialMap.ext fun y t => by
      obtain ⟨x,rfl⟩ := t
      exact (congrArg i.app (left x)).symm) rfl rfl
    (PartialMap.ext fun y _ => (w (j.app y)).trans (base y)) rfl
  exact ⟨⟨j,left,base,
    ⟨fun y t => s.val (y,t) trivial,fun f y t => s.natural f (y,t) trivial,
      fun y => val_eq l y trivial,fun y => val_eq r y trivial⟩,
    fun x t => val_eq u (i.app x,t) ⟨x,rfl⟩,fun y t => val_eq d (y,t) trivial⟩⟩

end OverInclusion
end WeakUnits.Pasting.Fillers
