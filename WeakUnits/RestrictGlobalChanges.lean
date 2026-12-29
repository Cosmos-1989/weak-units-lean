module
public import WeakUnits.Coreflection
public import WeakUnits.GlobalComparison

@[expose] public section

/-! # Restricting natural zigzags to full subcategories stable under weak equivalence -/
namespace WeakUnits.Theta.Direct.Grid.Global
open Ordinary (Relative RelFun Zigzag)
open Coreflection (full)
noncomputable section
variable {C D : Relative.{1,0}} {P : C.Obj → Prop} {Q : D.Obj → Prop}
variable {F G H : RelFun C D}

def Stable {J : Relative.{1,0}} (R : J.Obj → Prop) : Prop :=
  ∀ {X Y} (f : J.Hom X Y), J.weak f → (R X ↔ R Y)

def Preserves (P : C.Obj → Prop) (Q : D.Obj → Prop) (F : RelFun C D) :=
  ∀ x, P x → Q (F.obj x)

def restrict (F : RelFun C D) (h : Preserves P Q F) :
    RelFun (full C P) (full D Q) where
  obj x := ⟨F.obj x.val,h x.val x.property⟩
  map f := F.map f
  one _ := F.one _
  mul _ _ := F.mul _ _
  weak _ := F.weak _

theorem stable_along (q : Stable (J := D) Q) (e : Zigzag F G) (x : C.Obj) :
    Q (F.obj x) ↔ Q (G.obj x) := by
  induction e with
  | step w => exact q _ (w.weak x)
  | refl => rfl
  | rev _ t => exact t.symm
  | join _ _ a b => exact a.trans b

theorem along (q : Stable (J := D) Q) (e : Zigzag F G) (f : Preserves P Q F) :
    Preserves P Q G := fun x b => (stable_along q e x).mp (f x b)

theorem restrict_zigzag (q : Stable (J := D) Q) (e : Zigzag F G)
    (f : Preserves P Q F) (g : Preserves P Q G) :
    Zigzag (restrict F f) (restrict G g) := by
  induction e with
  | step w =>
    exact .step ⟨fun x => w.val x.val,fun x => w.weak x.val,fun a => w.natural a⟩
  | refl => exact .refl _
  | rev _ t => exact .rev (t g f)
  | join a _ t s =>
    have k := along q a f
    exact .join (t f k) (s k g)

theorem full_ids (P : C.Obj → Prop) (h : Rezk.Kan.MG.Ids C) :
    Rezk.Kan.MG.Ids (full C P) := fun x => h x.val

end
end WeakUnits.Theta.Direct.Grid.Global
