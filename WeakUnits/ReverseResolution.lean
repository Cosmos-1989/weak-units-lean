module
public import WeakUnits.MappingDetection
public import WeakUnits.NerveVerticalEquivalence

@[expose] public section

/-! # A local left homotopy becomes global on every fibrant target -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
variable {n : Nat} {X Y Z : Space.{1} n} {f : Hom X Y} {g : Hom Y X}

theorem Invertible.reflect_pre {p : Hom X Y} (e : Invertible p) {u v : Hom Y Z}
    (h : Homotopic (p.comp u) (p.comp v)) : Homotopic u v := by
  obtain ⟨q,_,r⟩ := e
  exact (r.post u).trans ((h.pre q).trans (r.post v).symm)

/-- The comparison on each small family can be upgraded after
postcomposition. The global right homotopy is used twice, first to
obtain the trivial fibration and then to cancel it. -/
theorem global_after (l : Local (Hom.id X) (f.comp g))
    (r : Homotopic (g.comp f) (Hom.id Y)) (k : Fibrant Z) (a : Hom X Z) :
    Homotopic ((f.comp g).comp a) a := by
  have w : Invertible (compare f) := (comparison l r).invertible
  have e : Homotopic ((f.comp g).comp (enter f)) (enter f) :=
    w.reflect ((r.pre f).post (eta Y))
  obtain ⟨b,t⟩ := Anodyne.extend (enter_anodyne f) k a
  exact t ▸ e.post b

theorem Homotopic.on_families {u v : Hom X Y} (e : Homotopic u v) : Local u v :=
  fun _ => ⟨⟨fun _ => True,fun _ _ _ _ => trivial⟩,fun _ => trivial,e.pre _⟩

/-- The reverse functor also becomes a trivial fibration after the
same replacement construction, even without a global left homotopy
of the original diagrams. -/
theorem reverse_comparison (l : Local (Hom.id X) (f.comp g))
    (r : Homotopic (g.comp f) (Hom.id Y)) : Trivial (compare g) := by
  obtain ⟨h,e⟩ := Anodyne.extend (eta_anodyne X) (total_fibrant g) (f.comp (enter g))
  apply (isFibreMap g).trivial h (local_path r.symm.on_families e)
  apply Anodyne.reflect (eta_anodyne X) (isFibrant _)
  have w := congrArg (fun k => Hom.comp k (compare g)) e
  exact w.symm ▸ global_after l r (isFibrant _) (eta X)

theorem reverse_resolve {X Y : Space.{1} 1} {f : Hom X Y} {g : Hom Y X}
    (l : Local (Hom.id X) (f.comp g)) (r : Homotopic (g.comp f) (Hom.id Y)) :
    Resolved g :=
  ⟨reverse_comparison l r,fun k =>
    reverse_comparison (f := levelMap f k) (l.level k) (r.level k)⟩

end
end WeakUnits.Rezk.Kan
