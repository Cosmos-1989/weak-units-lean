module
public import WeakUnits.TransportGraph
public import WeakUnits.SaturationEquivalence
public import WeakUnits.MapsOnFibres

@[expose] public section

/-! # Saturation of a split map over a common base can be checked in the strict fibre -/
namespace WeakUnits.Pasting
noncomputable section
namespace ComponentsOf
variable {A B S : Simp} {n : Nat} {p : Map A S} {q : Map B S} {f : Map A B} {r : Map B A}
open Arc (Rel Joins fibre)

theorem over_path {u : Map B B} (k : KanFibration q) (e : u.thenMap q = q)
    {x y : B.obj 0} (h : Components.Path B.edges x y) :
    Rel q (u.app x) x ↔ Rel q (u.app y) y := by
  induction h with
  | step w =>
    obtain ⟨t,rfl,rfl⟩ := w
    have a : Joins q (q.app t) (Arc.atEnd t 0) (Arc.atEnd t 1) := ⟨t,rfl,rfl,rfl⟩
    exact Joins.transport k (Joins.map u (identity S) e a) a
  | rev _ h => exact h.symm
  | concat _ _ g h => exact g.trans h

variable (a : f.thenMap q = p) (b : r.thenMap p = q) (d : f.thenMap r = identity A)

def overFibre (a : f.thenMap q = p) (s : S.obj 0) :
    Map (fibre p s).toSimp (fibre q s).toSimp :=
  Over.map p q (f := f) (g := identity S) (fun t => congrArg (fun g => Map.app g t) a) rfl

include b d in
theorem fibre_zero (k : KanFibration q) {s : S.obj 0} (t : (fibre q s).toSimp.obj 0) :
    f.saturation.has t.val ↔ (overFibre a s).saturation.has t := by
  refine ⟨fun h => ?_,move_image (i := (fibre p s).incl) (j := (fibre q s).incl)
    (f := overFibre a s) (g := f) (fun _ => rfl)⟩
  obtain ⟨x,e⟩ := image_zero.mp h
  have l : (r.thenMap f).thenMap q = q := (congrArg r.thenMap a).trans b
  have w : Rel q (f.app (r.app t.val)) t.val :=
    (over_path k l (x := f.app x) (y := t.val) (Quotient.exact e)).mp
      (Arc.Rel.of_eq (congrArg f.app (congrArg (fun g => Map.app g x) d)))
  exact image_zero.mpr ⟨(overFibre b s).app t,Arc.to_fibre w⟩

include b d in
theorem fibre_image (k : KanFibration q) {s : S.obj 0} (t : (fibre q s).toSimp.obj n) :
    f.saturation.has t.val ↔ (overFibre a s).saturation.has t := by
  refine ⟨fun h => ?_,move_image (i := (fibre p s).incl) (j := (fibre q s).incl)
    (f := overFibre a s) (g := f) (fun _ => rfl)⟩
  exact (overFibre a s).reflects (Arrow.pick 0)
    ((fibre_zero a b d k ((fibre q s).toSimp.act (Arrow.pick 0) t)).mp
      (f.saturation.stable _ h))

end ComponentsOf
end
end WeakUnits.Pasting
