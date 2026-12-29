module
public import WeakUnits.LocalizedPointTransport
public import WeakUnits.EnrichedComparisonProducts
public import WeakUnits.LocalizedWhiskering

@[expose] public section

/-! # Mapping spaces via a faithful relative equivalence into simplicial presheaves -/
namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open Ordinary (Relative RelFun)
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
namespace ViaModels
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {A : Relative.{1,0}}
  {F : RelFun A (diagrams M)} {h : MG.Ids A} {X Y Z : A.Obj}

structure Comparison (F : RelFun A (diagrams M)) (h : MG.Ids A) where
  theory : Theory M
  presents : MG.Presents (via M)
  equivalence : MG.Equivalence F
  injective : ∀ {X Y}, Function.Injective (F.map (a := X) (b := Y))

abbrev space (F : RelFun A (diagrams M)) (X Y : A.Obj) :=
  asSpace ((F.obj X).val.maps (F.obj Y).val)

variable (P : Comparison F h)

def constants (F : RelFun A (diagrams M)) (X Y : A.Obj) :
    Hom (Zero.pointwise (A.Hom X Y)) (space F X Y) :=
  ⟨fun {_ k} f => Theta.Positive.Parameters.const (Pasting.simplex k) (F.map f),fun _ _ _ => rfl⟩

include P in
theorem mono (X Y : A.Obj) : Mono (constants F X Y) :=
  fun p k _ _ e => P.injective (plain_mono (F.obj X) (F.obj Y) p k e)

def standard (X Y : A.Obj) := direct P.theory P.presents (F.obj X) (F.obj Y)

theorem lift (X Y : A.Obj) :
    ∃ b : Hom (space F X Y) (MG.maps h X Y), Invertible b ∧
      (constants F X Y).comp b = MG.localizedPoints h X Y ∧
      Homotopic (b.comp (MG.action F h (Theory.model_ids M) X Y)) (standard P X Y) := by
  refine MG.lift_comparison _ _ P.equivalence _ (mono P X Y) _
    (direct_equivalence P.theory P.presents (F.obj X) (F.obj Y)) ?_
  intro k f
  exact app_eq (n := 0) (p := ()) (k := k)
    (relative_triangle P.theory P.presents (F.obj X) (F.obj Y)).choose_spec.2.1 (F.map f)

def comparison (X Y : A.Obj) := (lift P X Y).choose

theorem equivalence (X Y : A.Obj) : Invertible (comparison P X Y) :=
  (lift P X Y).choose_spec.1

theorem point (f : A.Hom X Y) (k : Nat) :
    (comparison P X Y).app ((constants F X Y).app (p := ()) (k := k) f) =
      (MG.localizedPoints h X Y).app (p := ()) (k := k) f :=
  app_eq (n := 0) (p := ()) (k := k) (lift P X Y).choose_spec.2.1 f

theorem triangle (X Y : A.Obj) :
    Homotopic ((comparison P X Y).comp (MG.action F h (Theory.model_ids M) X Y))
      (standard P X Y) :=
  (lift P X Y).choose_spec.2.2

theorem product (X Y Z : A.Obj) :
    MG.Square h X Y Z (multiply (F.obj X) (F.obj Y) (F.obj Z))
      (comparison P X Y) (comparison P Y Z) (comparison P X Z) :=
  MG.descend_product P.equivalence (triangle P X Y) (triangle P Y Z) (triangle P X Z)
    (direct_mul P.theory P.presents (F.obj X) (F.obj Y) (F.obj Z))

end ViaModels
end
end WeakUnits.Rezk.Kan.Enriched
