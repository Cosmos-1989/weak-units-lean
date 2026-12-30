module
public import WeakUnits.UniversalBoundaryTransport

@[expose] public section

/-! # Canonical identification on restriction to the lower site -/
namespace WeakUnits.Theta
open Site
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {X Y Z K : Pre C} {F G : Pre D}
namespace Basis
variable (b : Basis d H) (j : FullyFaithful H.i) {N : SetPre D}
    (a : Transform N.const (X.pull H.i))
def sectionAt : Transform N.const ((d.fixed (H.extend a)).pull H.i) :=
  H.restrict (F := N.const) (d.lift (H.extend a))

theorem inverse_left :
    (sectionAt (d := d) a).thenMap (b.prescribed j a) = Transform.id N.const := by
  let e := Reduction.restricted j N
  apply Transform.ext
  intro x n t
  refine Eq.trans ?_ (e.left (x := x) t)
  exact congrArg (e.inv.app (x := x))
    (((N.const.pull H.r).level n).ident (x := H.i.obj x) (e.to.app (x := x) t))

include b j in
theorem section_onto (x : D.Obj) (m : Nat)
    (v : ((d.fixed (H.extend a)).obj (H.i.obj x)).obj m) :
    ∃ t, ((sectionAt (d := d) a).val x).app t = v := by
  let e := Reduction.restricted j N
  obtain ⟨u,w⟩ := d.lift_onto (H.extend a) (b.included x) m v
  exact ⟨e.inv.app (x := x) u,
    (congrArg (@((d.lift (H.extend a)).val (H.i.obj x)).app m) (e.right (x := x) u)).trans w⟩

theorem inverse_right :
    (b.prescribed j a).thenMap (sectionAt (d := d) a) =
      Transform.id ((d.fixed (H.extend a)).pull H.i) := by
  apply Transform.ext
  intro x n t
  obtain ⟨u,rfl⟩ := b.section_onto j a x n t
  exact congrArg (@((sectionAt (d := d) a).val x).app n)
    (congrArg (fun z : Transform N.const N.const => (z.val x).app (m := n) u)
      (b.inverse_left j a))

theorem lift_restrict :
    (sectionAt (d := d) a).thenMap ((d.forget (H.extend a)).pull H.i) = a :=
  H.restrict_extend a

end Basis
end
end WeakUnits.Theta
