module
public import WeakUnits.WirePaddingStatement

@[expose] public section

/-! # Common refinements give homotopies of the actual nerves of strings -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
def stringCategory (x : Tile G) : Ordinary.Category.{0,0} where
  Obj := StringOf x
  Hom a b := PLift (ColumnRefines a b)
  one a := ⟨(column_refines _ _).mp (refl (asTable a))⟩
  mul f g := ⟨(column_refines _ _).mp
    (trans ((column_refines _ _).mpr f.down) ((column_refines _ _).mpr g.down))⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

variable {u v : StringOf x → StringOf r}

def stringMap (p : Ordered u) : Ordinary.Fun (stringCategory x) (stringCategory r) where
  obj := u
  map h := ⟨p h.down⟩
  one _ := rfl
  mul _ _ := rfl

def comparison (p : Ordered u) (q : Ordered v) (e : ∀ a, ColumnRefines (u a) (v a)) :
    Bar.Change (stringMap p) (stringMap q) :=
  ⟨fun a => ⟨e a⟩,fun _ => rfl⟩

theorem Steps.homotopic (h : Steps x r n u v) :
    Pasting.Homotopic (Bar.induced (stringMap h.ordered.1)) (Bar.induced (stringMap h.ordered.2)) := by
  induction h with
  | same => exact .refl _
  | via _ p q e f t ih =>
    exact .trans (.step (comparison p q e).path)
      (.trans (.symm (.step (comparison t.ordered.1 q f).path)) ih)

theorem Steps.contract {c : StringOf r} (h : Steps x r n u (fun _ => c)) :
    Pasting.Homotopic (Bar.induced (stringMap h.ordered.1))
      (Bar.induced (Bar.fix (K := stringCategory r) (stringCategory x) c)) :=
  h.homotopic

end
end WeakUnits.Cells.Plane.Tiling
