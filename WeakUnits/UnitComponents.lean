module
public import WeakUnits.SaturatedSquare

@[expose] public section

/-! # Recognizing the identity components by homotopies of families -/

namespace WeakUnits.Pasting
open ComponentsOf (image_zero target homotopic saturated)
open Degeneracy (inject)
variable {X Y Z : Simp} {d : Map X Y} {r : Map Y X}

/-- A path of vertices, allowing either orientation. -/
inductive ConnectedBy (X : Simp) : X.obj 0 → X.obj 0 → Prop
  | edge (z : X.obj 1) : ConnectedBy X (X.act (Cylinder.const 0 0) z) (X.act (Cylinder.const 1 0) z)
  | rev {x y} : ConnectedBy X x y → ConnectedBy X y x
  | join {x y z} : ConnectedBy X x y → ConnectedBy X y z → ConnectedBy X x z

def Meets (d : Map X Y) (y : Y.obj 0) : Prop := ∃ x, ConnectedBy Y (d.app x) y

/-- Every family whose vertices lie in identity components is homotopic
to the family of identities at its sources. -/
def IdentityFamilies (d : Map X Y) (r : Map Y X) : Prop :=
  ∀ {Z : Simp} (g : Map Z Y), (∀ z : Z.obj 0, Meets d (g.app z)) →
    Homotopic ((g.thenMap r).thenMap d) g

theorem connectedBy_iff {x y : X.obj 0} : ConnectedBy X x y ↔ X.cls x = X.cls y := by
  constructor
  · intro h
    induction h with
    | edge z => exact Quotient.sound (Components.Path.step (G := X.edges) ⟨z,rfl,rfl⟩)
    | rev _ ih => exact ih.symm
    | join _ _ a b => exact a.trans b
  intro e
  have h : Components.Path X.edges x y := Quotient.exact e
  clear e
  induction h with
  | step e => obtain ⟨z,rfl,rfl⟩ := e; exact .edge z
  | rev _ ih => exact .rev ih
  | concat _ _ a b => exact .join a b

theorem meets_iff {y : Y.obj 0} : Meets d y ↔ d.saturation.has y :=
  (exists_congr fun _ => connectedBy_iff).trans image_zero.symm

theorem identityFamilies_iff (s : d.thenMap r = identity X) :
    IdentityFamilies d r ↔ HEquiv (inject d) := by
  let A := d.saturation
  let p := A.incl.thenMap r
  constructor
  · intro h
    have w := h A.incl fun z => meets_iff.mpr z.property
    let j : Map A.toSimp (full A.toSimp).toSimp := ⟨fun z => ⟨z,trivial⟩,fun _ _ => rfl⟩
    refine ⟨p,.of_eq s,?_⟩
    exact (homotopic (S := full A.toSimp) w (saturated d)
      (fun _ => d.sat _) (fun {_ _} _ => Subtype.property _)).pre j
  rintro ⟨q,_,e⟩ Z g a
  let f : Map Z A.toSimp := target g fun z =>
    d.reflects (Arrow.pick 0) ((congrArg d.saturation.has (g.natural _ z)).mp
      (meets_iff.mp (a _)))
  have b : Homotopic (q.thenMap d) A.incl := e.post A.incl
  have c : Homotopic q p := by
    have v := b.post r
    change Homotopic (q.thenMap (d.thenMap r)) p at v
    rw [s] at v
    exact v
  exact ((c.symm.post d).trans b).pre f

end WeakUnits.Pasting
