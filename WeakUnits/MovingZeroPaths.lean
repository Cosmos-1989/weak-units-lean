module
public import WeakUnits.TruncatedUnion

@[expose] public section

/-! # The space of lifts of a path in a family of sets is empty or acyclic -/
namespace WeakUnits.Pasting.Fillers
open Arc (fibre atEnd)
open Theta.Indexed (Extensions)
variable {X Y : Simp} {p : Map X Y} {x y : X.obj 0}

theorem acyclic_between (k : KanObject X) (h : Truncated X)
    (a : Nonempty ((between x y).obj 0)) : Acyclic (between x y) := by
  let C := fibre X.quotient (X.cls x)
  have f : KanFibration C.incl :=
    sub_fibration (fun {_ _ _ _} e s => e.symm.trans s)
  let z : C.toSimp.obj 0 := ⟨x,X.quotient_zero x⟩
  obtain ⟨g,w⟩ := path_model (acyclic_fibre h (X.cls x)) f k z y
  obtain ⟨u,l,r⟩ := w
  let v := u.app (Classical.choice a)
  have t : Acyclic (fibre C.incl y).toSimp := by
    intro L W b
    exact ⟨⟨fun _ => (fibre C.incl y).toSimp.constant v _,fun i _ =>
      ((fibre C.incl y).toSimp.constant_natural v i).symm⟩,
      fun t r => Subtype.ext (Subtype.ext
        ((show (C.incl).app ((fibre C.incl y).toSimp.constant v _).val = _
          from ((fibre C.incl y).toSimp.constant v _).property).trans
            (b.val t r).property.symm))⟩
  intro L U b
  exact t.transfer (between_kan k x y) (p := g) ⟨u,l,r⟩ U b

/-- The two endpoints and the entire moving base path are prescribed. -/
theorem zero_paths (k : KanFibration p) (e : Fin 2 → X.obj 0)
    (w : Y.obj 1) (s : ∀ j, p.app (e j) = atEnd w j)
    (h : Truncated (fibre p (atEnd w 0)).toSimp)
    (a : Nonempty ((Extensions p e w).obj 0)) : Acyclic (Extensions p e w) := by
  obtain ⟨a₀,g,u,l,r⟩ := Moving.model p w e s k
  have t : Acyclic (between a₀ (Moving.mark p w e s 0)) :=
    acyclic_between (Over.kan p k _) h ⟨g.app (Classical.choice a)⟩
  intro L U b
  exact t.transfer (kan (Arc.over p e w s) k) (p := u) ⟨g,r,l⟩ U b

end WeakUnits.Pasting.Fillers
