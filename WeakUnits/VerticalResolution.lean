module
public import WeakUnits.SmallWeakEquivalence

@[expose] public section

/-! # A fibrant replacement square for a large map of multisimplicial spaces -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X Y Z T : Space.{1} n}
open Tree (free up down)
variable {f : Hom X Y} {g : Hom Y X}

abbrev fibrant (Y : Space.{1} n) := free Cylinder (endMap Y)
abbrev eta (Y : Space.{1} n) := up Cylinder (endMap Y)

theorem isFibrant (Y : Space.{1} n) : Fibrant (fibrant Y) :=
  Tree.right Cylinder (endMap Y) (all _)

theorem eta_anodyne (Y : Space.{1} n) : Anodyne (eta Y) := anodyne_up _

abbrev total (f : Hom X Y) := free Cylinder (f.comp (eta Y))
abbrev enter (f : Hom X Y) := up Cylinder (f.comp (eta Y))
abbrev compare (f : Hom X Y) := down Cylinder (f.comp (eta Y))

theorem commutes (f : Hom X Y) :
    (enter f).comp (compare f) = f.comp (eta Y) := rfl

theorem isFibreMap (f : Hom X Y) : FibreMap (compare f) :=
  Tree.right _ _ (all _)

theorem total_fibrant (f : Hom X Y) : Fibrant (total f) :=
  (isFibreMap f).domain (isFibrant _)

theorem enter_anodyne (f : Hom X Y) : Anodyne (enter f) := anodyne_up _

theorem local_path (l : Local (Hom.id X) (f.comp g))
    {h : Hom (fibrant Y) (total f)} (e : (eta Y).comp h = g.comp (enter f))
    {B : Space.{0} n} (a : Hom B (total f)) :
    Homotopic a ((a.comp (compare f)).comp h) := by
  obtain ⟨d,p⟩ := Tree.factor a
  obtain ⟨S,v,b⟩ := l d
  obtain ⟨u,rfl⟩ := p S v
  let i := Tree.includeAll Cylinder (f.comp (eta Y)) S
  have j : Homotopic i ((i.comp (compare f)).comp h) := by
    apply Anodyne.reflect (anodyne (f.comp (eta Y)) S) (total_fibrant _)
    have w := b.post (enter f)
    have r := congrArg (Hom.comp ((incl S).comp f)) e
    exact r.symm ▸ (show Homotopic ((incl S).comp (enter f))
      (((incl S).comp f).comp (g.comp (enter f))) from w)
  exact j.pre u

/-- On making both sides fibrant the realization comparison becomes
    a trivial fibration. This statement simultaneously controls all
    finite dimensions of the parameter space. -/
theorem comparison (l : Local (Hom.id X) (f.comp g)) (r : Homotopic (g.comp f) (Hom.id Y)) :
    Trivial (compare f) := by
  obtain ⟨h,e⟩ := Anodyne.extend (eta_anodyne Y) (total_fibrant f) (g.comp (enter f))
  apply (isFibreMap f).trivial h (local_path l e)
  apply Anodyne.reflect (eta_anodyne Y) (isFibrant _)
  have w := congrArg (fun k => Hom.comp k (compare f)) e
  exact w.symm ▸ r.post (eta Y)

end
end WeakUnits.Rezk.Kan
