module
public import WeakUnits.LabelledFunctorArrows

@[expose] public section

/-! # The objects and arrows of the category of indexed local systems -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}

structure System (B : Bases J C) where
  parameter : J.Obj
  values : Values (B.obj parameter)
  good : Good values

namespace System
variable {M N R : System B}

def family (M : System B) := pack M.values M.good

structure Hom (M N : System B) where
  base : J.Hom M.parameter N.parameter
  val : Natural (B.map base) M.values N.values

def ident (M : System B) : M.Hom M :=
  ⟨J.one M.parameter,(Natural.id M.values).along (B.one M.parameter).symm⟩

def comp (f : M.Hom N) (g : N.Hom R) : M.Hom R :=
  ⟨J.mul f.base g.base,(f.val.comp g.val).along (B.mul f.base g.base).symm⟩

def Hom.induced (f : M.Hom N) : M.family.Hom N.family where
  base := f.base
  val i := ⟨applySum f.val i,fun u t => apply_move f.val (C.unit i) u t⟩
  natural a := Transform.ext fun _ _ t => apply_move f.val a (Arrow.ident _) t
  over _ := rfl

theorem faithful : Function.Injective (Hom.induced (M := M) (N := N)) := by
  rintro ⟨u,f⟩ ⟨v,g⟩ e
  have k : u = v := congrArg IndexedFamily.Hom.base e
  subst v
  exact congrArg (Hom.mk u) (applySum_injective fun i m =>
    congrArg (fun a => (IndexedFamily.Hom.val a i).val m) e)

theorem induced_identity (M : System B) :
    (ident M).induced = IndexedFamily.ident M.family :=
  IndexedFamily.Hom.ext rfl fun i => Transform.ext fun m _ t =>
    congrArg (fun a => Map.app a t) (apply_along (Natural.id M.values) (B.one M.parameter).symm i m)

theorem induced_comp (f : M.Hom N) (g : N.Hom R) :
    (comp f g).induced = IndexedFamily.compose f.induced g.induced :=
  IndexedFamily.Hom.ext rfl fun i => Transform.ext fun m _ t =>
    congrArg (fun a => Map.app a t) (apply_along (f.val.comp g.val) (B.mul f.base g.base).symm i m)

def Weak (f : M.Hom N) : Prop :=
  J.weak f.base ∧ ∀ x, HEquiv (f.val.val x)

theorem induced_iff (f : M.Hom N) : IndexedFamily.Weak f.induced ↔ Weak f := by
  refine and_congr_right fun _ => ?_
  have t (x : Cell (B.obj M.parameter)) :
      HEquiv (f.induced.on x.site x.val) ↔ HEquiv (f.val.val x) := by
    have h := HEquiv.of_iso (restored M.values M.good x)
    have k := HEquiv.of_iso (restored N.values N.good ((change (B.map f.base)).obj x))
    exact ⟨fun w => HEquiv.cancel_right k (h.comp w),fun w => HEquiv.cancel_left h (w.comp k)⟩
  exact ⟨fun h x => (t x).mp (h _ _ _),fun h i n x => (t ⟨i,n,x⟩).mpr (h _)⟩

end System

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
