module
public import WeakUnits.RimSeparation

@[expose] public section

/-! # The reduced test on every shape mapping into a lower globe -/
namespace WeakUnits.Theta
open Site
noncomputable section
namespace Reduction
variable {C D : Cat} {H : Reduction C D} (i : FullyFaithful H.i) {x : C.Obj} {y : D.Obj}

theorem down_arrow (f : C.hom x (H.i.obj y)) :
    D.mul (H.r.map f) (H.counit y) = H.toLower f := by
  unfold counit
  rw [← H.source,C.right]

theorem down_injective : Function.Injective (@H.r.map x (H.i.obj y)) := by
  intro f g e
  rw [← H.higher f,← H.higher g,← down_arrow,← down_arrow,e]

include i in
theorem down_surjective (b : D.hom (H.r.obj x) (H.r.obj (H.i.obj y))) :
    ∃ a : C.hom x (H.i.obj y), H.r.map a = b := by
  let a := H.toHigher (x := x) (D.mul b (H.counit y))
  have e : D.mul (H.r.map a) (H.counit y) = D.mul b (H.counit y) :=
    (down_arrow a).trans (H.lower _)
  have t := congrArg (fun f => D.mul f (inverse i y)) e
  rw [D.assoc,D.assoc,counit_right i,D.right,D.right] at t
  exact ⟨a,t⟩

def lowRepresentable (y : D.Obj) :
    SetIso (yo (H.i.obj y)) ((yo (H.r.obj (H.i.obj y))).pull H.r) :=
  NatMap.iso ⟨H.r.map,fun f g => H.r.comp f g⟩
    (fun _ => down_injective) (fun _ => down_surjective i)

def lowerRim (n : Nat) (z : (theta n).Obj) :
    SetIso ((Support.thetaSystem (n+1)).proper ((top n).i.obj z)).asPre
      (((Support.thetaSystem n).proper z).asPre.pull (top n).r) := by
  let e := (top n).representable z
  exact ⟨⟨fun f => ⟨_,(SetIso.Takes.reverse (boundary n z) f.val).mp f.property⟩,
           fun f g => Subtype.ext (e.inv.natural f g.val)⟩,
    ⟨fun f => ⟨_,(boundary n z f.val).mp f.property⟩,fun f g => Subtype.ext (e.to.natural f g.val)⟩,
    fun f => Subtype.ext (e.right f.val),fun f => Subtype.ext (e.left f.val)⟩

end Reduction
end
end WeakUnits.Theta
