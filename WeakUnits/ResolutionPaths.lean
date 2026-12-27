module
public import WeakUnits.AcyclicResolution

@[expose] public section

/-! # Comparison of path identifications from an acyclic resolution -/

namespace WeakUnits.Pasting.Fillers
open Arc (fibre atEnd)

namespace ResolutionPaths
variable {X Y : Simp} (p : Map X Y) {s : X.obj 0}
    (c d : Contraction (finish s)) (y : Y.obj 0)

/-- Choose a path from the fixed vertex of a resolution to each
point, then project to the base. Its terminal vertex stays fixed on
the fibre. -/
def pathMap : Map (fibre p y).toSimp (between (p.app s) y) :=
  Over.map (f := c.sectionMap.thenMap (transportHead s p)) (g := identity Y)
    p (finish (p.app s)) (fun t => congrArg p.app (c.right t)) rfl

theorem equivalence (a : Acyclic X) (t : KanFibration p) (v : KanObject Y) :
    HEquiv (pathMap p c y) :=
  fibres_over (p := c.sectionMap.thenMap (transportHead s p)) t (finish_kan v _)
    v a (head_acyclic v _) (fun z => congrArg p.app (c.right z)) y

/-- For a fixed transported vertex the comparison is canonical up
to a homotopy relative to both endpoints. -/
def change : Homotopy (pathMap p c y) (pathMap p d y) where
  run z u := ⟨(transportHead s p).app (c.run (d.sectionMap.app z.val) u),
    (congrArg p.app ((c.over _ _).trans (d.right _))).trans z.property⟩
  natural u z r := by
    apply Subtype.ext
    exact (congrArg (transportHead s p).app
      ((congrArg (fun a => c.run a (u.comp r)) (d.sectionMap.natural u z.val)).trans
        (c.natural u _ r))).trans ((transportHead s p).natural u _)
  start z := Subtype.ext (congrArg (transportHead s p).app
    ((c.start _).trans (congrArg c.sectionMap.app (d.right z.val))))
  finish z := Subtype.ext (congrArg (transportHead s p).app (c.finish _))

/-- Changing the transported point gives an equivalence between the
two path spaces, unique up to homotopy under the fibre. -/
theorem compare {s' : X.obj 0} (d : Contraction (finish s'))
    (a : Acyclic X) (t : KanFibration p) (v : KanObject Y) :
    ∃ e : Map (between (p.app s) y) (between (p.app s') y),
      HEquiv e ∧ Homotopic ((pathMap p c y).thenMap e) (pathMap p d y) ∧
      ∀ f, Homotopic ((pathMap p c y).thenMap f) (pathMap p d y) → Homotopic e f := by
  obtain ⟨i,h,l⟩ := equivalence p c y a t v
  refine ⟨i.thenMap (pathMap p d y), (HEquiv.comp (f := i) ⟨_,l,h⟩
    (equivalence p d y a t v)),h.post (pathMap p d y),?_⟩
  intro f w
  exact (w.symm.pre i).trans (l.post f)

end ResolutionPaths
end WeakUnits.Pasting.Fillers
