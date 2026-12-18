module
public import WeakUnits.RelativeRetraction
public import WeakUnits.KanEquivalence
public import WeakUnits.VerticalInclusion

@[expose] public section

/-! # Completeness as a trivial fibration on the union of identity components -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

open Track
namespace Degeneracy
variable {d : Map Y X} {p : Map X Z} {r : Map X Y} {e : Map B A} {s : Map A B}
    {i : Map A X} {j : Map B Y}

def project (d : Map Y X) (r : Map X Y) : Map d.saturation.toSimp Y :=
  d.saturation.incl.thenMap r

def inject (d : Map Y X) : Map Y d.saturation.toSimp :=
  ⟨fun t => ⟨d.app t,d.sat t⟩,fun u t => Subtype.ext (d.natural u t)⟩

theorem trivial_projection (k : OverBase d r r) : TrivialFibration (project d r) := by
  obtain ⟨H⟩ := deform k
  intro K U V i a b e
  let t : PartialMap (line U) X :=
    ⟨fun x g => H.run.val ((a.val x.1 g).val,x.2) (a.val x.1 g).property,by
      intro m n v x g
      refine Eq.trans ?_ (H.run.natural v ((a.val x.1 g).val,x.2) (a.val x.1 g).property)
      exact H.run.val_eq _ _ (Prod.ext (congrArg Subtype.val (a.natural v _ _)) rfl)⟩
  have start : along t 0 = (b.post d).restr i :=
    PartialMap.ext fun x g => (H.start _ _).trans (congrArg d.app (val_eq e x g))
  have over : t.post r = (cylinder b).restr (mono i) :=
    PartialMap.ext fun x g => (H.still _ _ _).trans (val_eq e x.1 g)
  obtain ⟨F,m,q,z⟩ := Track.lift k.kan i 0 t (b.post d) (cylinder b) start over
    (PartialMap.ext fun _ _ => k.split _)
  have h {n} (x : K.obj n) (g : V.has x) : d.saturation.has ((along F 1).val x g) :=
    Track.sat F x g (by rw [q]; exact d.sat _) (const 1 _)
  exact ⟨⟨fun x g => ⟨_,h x g⟩,fun u x g => Subtype.ext ((along F 1).natural u x g)⟩,
    PartialMap.ext fun x g => Subtype.ext ((val_eq m (x,const 1 _) g).trans (H.finish _ _)),
    PartialMap.ext fun x g => val_eq z (x,const 1 _) g⟩

theorem test_of_trivial (sec : ∀ {n} (t : Y.obj n), r.app (d.app t) = t)
    (h : TrivialFibration (project d r)) : Vertical.Anodyne (inside d.range d.saturation) := by
  have e : (inject d).thenMap (project d r) = identity Y := Map.ext sec
  have w : HEquiv (inject d) := HEquiv.cancel_right (.of_trivial h)
    (by rw [e]; exact ⟨identity _,.refl _,.refl _⟩)
  have a : Theta.VerticalTest (inject d) := w.vertical (fun _ _ _ h => (sec _).symm.trans
    ((congrArg (project d r).app h).trans (sec _)))
  apply Vertical.Anodyne.change (A := (inject d).range.asPart) a
  intro n x
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,congrArg Subtype.val h⟩
  rintro ⟨t,h⟩
  exact ⟨t,Subtype.ext h⟩

theorem test_iff (sec : ∀ {n} (t : Y.obj n), r.app (d.app t) = t)
    (k : KanFibration r) :
    Vertical.Anodyne (inside d.range d.saturation) ↔ TrivialFibration (project d r) :=
  ⟨fun h => trivial_projection ⟨sec,fun _ => sec _,k,h⟩,test_of_trivial sec⟩
end Degeneracy
end WeakUnits.Pasting
