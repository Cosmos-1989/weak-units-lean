module
public import WeakUnits.RelativePrincipalPushout

@[expose] public section

/-! # The tensor with a simplicial set in which all boundary fibres are collapsed -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace BoundaryTensor

structure Cell (B : Part P) (K : Simp) (x : C.Obj) (n : Nat) where
  label : P.obj x
  parameter : ¬ B.has label → K.obj n

theorem Cell.ext {a b : Cell B K x n} (e : a.label = b.label)
    (h : ∀ i j, a.parameter i = b.parameter j) : a = b := by
  cases a
  cases b
  cases e
  exact congrArg (Cell.mk _) (funext fun i => h i i)

theorem Cell.boundary {a b : Cell B K x n} (e : a.label = b.label)
    (h : B.has a.label) : a = b :=
  Cell.ext e (fun i _ => (i h).elim)

def obj (B : Part P) (K : Simp) : Pre C where
  obj x := {
    obj := Cell B K x
    act u s := ⟨s.label,fun h => K.act u (s.parameter h)⟩
    ident _ := Cell.ext rfl fun _ _ => K.ident _
    comp _ _ _ := Cell.ext rfl fun _ _ => K.comp _ _ _ }
  act f := ⟨fun s => ⟨P.res f s.label,fun h => s.parameter (old_before f h)⟩,
    fun _ _ => rfl⟩
  ident s := Cell.ext (P.ident s.label) fun _ _ => rfl
  comp f g s := Cell.ext (P.comp f g s.label) fun _ _ => rfl

def first (P : SetPre C) (K : Simp) : Transform (P.const.tensor K) P.const :=
  ⟨fun _ => ⟨Prod.fst,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def base (B : Part P) (K : Simp) : Transform B.asPre.const (obj B K) :=
  ⟨fun _ => ⟨fun t => ⟨t.val,fun h => (h t.property).elim⟩,
    fun _ t => Cell.boundary rfl t.property⟩, fun f t => Cell.boundary rfl (B.stable f t.property)⟩

def variablePart (B : Part P) (K : Simp) : Transform (P.const.tensor K) (obj B K) :=
  ⟨fun _ => ⟨fun v => ⟨v.1,fun _ => v.2⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def collapse (B : Part P) (K : Simp) : Transform (obj B K) P.const :=
  ⟨fun _ => ⟨Cell.label,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem base_mono (B : Part P) (K : Simp) : SmallObject.Mono (base B K) :=
  fun _ _ _ _ e => Subtype.ext (congrArg Cell.label e)

theorem walls_mono (B : Part P) (K : Simp) : SmallObject.Mono (B.embed.const.tensor K) :=
  fun _ _ _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.mk.inj e).2

end BoundaryTensor

end WeakUnits.Theta.Attachment
