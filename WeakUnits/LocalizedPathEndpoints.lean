module
public import WeakUnits.LocalizedWeakCorner

@[expose] public section

/-! # Any inverting functor identifies two endpoints with a common section -/
namespace WeakUnits.Ordinary.Relative
universe u v
variable {C : Relative.{u,v}} {x y z : C.Obj}
theorem same_projection (p q : C.Hom x y) (u : C.Hom y x)
    (w : C.weak p) (l : C.mul u p = C.one y) (r : C.mul u q = C.one y) :
    C.embed.map p = C.embed.map q := by
  have e : C.embed.map (C.one x) = C.embed.map (C.mul p u) :=
    corner p (C.one x) u p w (C.left p) l
  have k : C.mul (C.mul p u) q = p := by rw [C.assoc,r,C.right]
  calc C.embed.map p = C.embed.map (C.mul (C.mul p u) q) := congrArg C.embed.map k.symm
    _ = C.loc.mul (C.embed.map (C.mul p u)) (C.embed.map q) := C.embed.mul _ _
    _ = C.loc.mul (C.embed.map (C.one x)) (C.embed.map q) :=
      congrArg (fun j => C.loc.mul j (C.embed.map q)) e.symm
    _ = C.embed.map q := C.loc.left _

end WeakUnits.Ordinary.Relative
