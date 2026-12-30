module
public import WeakUnits.BoundaryUnion
public import WeakUnits.StrictRepresentable
public import WeakUnits.SegalRelations

@[expose] public section

/-! # A globe boundary is strict by separation in the next representable -/
namespace WeakUnits.Theta
open Site
noncomputable section
namespace GlobeFaces
variable {n : Nat} {z : (theta n).Obj} {w : (theta (n+1)).Obj}
    (d : GlobeFaces (Support.thetaSystem (n+1)) ((Reduction.top n).i.obj z) w)

/-- A lower arrow belongs to the rim exactly when the two higher faces
agree on its inclusion. -/
theorem equalizer {x : (theta n).Obj} (f : (theta n).hom x z) :
    ((Support.thetaSystem n).proper z).has f ↔
      (theta (n+1)).mul ((Reduction.top n).i.map f) (d.face false) =
      (theta (n+1)).mul ((Reduction.top n).i.map f) (d.face true) := by
  rw [d.meet,(Support.thetaSystem n).proper_iff,include_active]
  exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

include d in
theorem core_detects_rim {x : (theta n).Obj} (f : (theta n).hom x z)
    (h : ∀ {u} (a : (theta n).hom u x), ((Support.thetaSystem n).core x).has a →
      ((Support.thetaSystem n).proper z).has ((theta n).mul a f)) :
    ((Support.thetaSystem n).proper z).has f := by
  apply (d.equalizer f).mpr
  apply (Strings.Representable.inclusion n w x).separated
  intro u a k
  have e := (d.equalizer _).mp (h a k)
  rw [(Reduction.top n).i.comp,(theta (n+1)).assoc,(theta (n+1)).assoc] at e
  exact e

include d in
theorem strict_rim :
    StrictSegal (Support.thetaSystem n) ((Support.thetaSystem n).proper z).asPre := by
  intro x
  have k := Strings.Representable.strict_yo z x
  let B := (Support.thetaSystem n).proper z
  apply bij_unique
  · intro f g e
    exact Subtype.ext (k.separated fun a h => congrArg B.embed.app (Label.at_eq e a h))
  intro t
  obtain ⟨p,hp⟩ := k.onto (t.post B.embed)
  have r {u} (a : (theta n).hom u x) h : (theta n).mul a p.point = (t.val a h).val :=
    (p.repr a).trans (Label.at_eq hp a h)
  have h := d.core_detects_rim p.point (fun a u => by
    rw [r a u]
    exact (t.val a u).property)
  exact ⟨⟨p.point,h⟩,Label.ext fun a u => Subtype.ext (r a u)⟩

end GlobeFaces
end
end WeakUnits.Theta
