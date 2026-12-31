module
public import WeakUnits.GridAxisReduction

@[expose] public section

/-! # Reading the horizontal simplicial space on the ordinary ordinal category -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Site Strings
open Pasting (Arrow Map HEquiv WeakMap)
open Multi Prolong Prolong.Full Prolong.Full.InnerIndex
noncomputable section
variable {C : Cat} {Y : Pre (delta C)} {n : Nat}
def outerSpace (Y : Pre (delta C)) : Pre (theta 1) where
  obj s := Y.obj (s.len,C.pt)
  act f := along Y C.pt f.outer
  ident {s _} x := Y.ident (x := (s.len,C.pt)) x
  comp {s t u _} f g x := by
    refine Eq.trans (Y.comp (x := (s.len,C.pt)) (y := (t.len,C.pt)) (z := (u.len,C.pt))
      (f.outer,C.unit C.pt) (g.outer,C.unit C.pt) x) ?_
    exact congrArg (fun a => (Y.act (x := (s.len,C.pt)) (y := (u.len,C.pt)) a).app x)
      (Prod.ext rfl (C.left _))

def ordinals : Reduction (delta base) (theta 1) where
  r := {
    obj := fun x => horizontal base x.1
    map := fun f => lift _ f.1
    ident := fun _ => horizontal_ext rfl
    comp := fun _ _ => horizontal_ext rfl }
  i := {
    obj := fun x => (x.len,())
    map := fun f => (f.outer,())
    ident := fun _ => rfl
    comp := fun _ _ => rfl }
  toLower f := ⟨f.1,fun _ _ _ => ()⟩
  toHigher f := (f.outer,())
  lower _ := Hom.ext rfl (fun _ _ _ _ => rfl)
  higher _ := rfl
  source _ _ := Hom.ext rfl (fun _ _ _ _ => rfl)
  target _ _ := Hom.ext rfl (fun _ _ _ _ => rfl)

theorem outer_injective (k : InjectiveFibrant Y) :
    InjectiveFibrant (outerSpace Y) :=
  ordinals.restrict_injective ((forgetInner C).restrict_injective k)

end
end WeakUnits.Theta.Positive.Rect.Direct
