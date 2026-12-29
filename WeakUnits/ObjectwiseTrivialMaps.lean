module
public import WeakUnits.MonomorphismTests

@[expose] public section

/-! # Maps lifting against all monomorphisms are objectwise trivial fibrations -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded.Monos
open WeakUnits.Rezk.Kan (Chains.Order)
variable {A B : Pre C} {p : Transform X Y} {g : Transform B Y}
open Positive.Entire (represented)
open Pasting (PartialMap)
variable {K : Simp} {U V : Pasting.Sub K}

def along (x : C.Obj) (a : PartialMap U (X.obj x)) :
    Transform ((represented x).tensor U.toSimp) X where
  val _ := ⟨fun t => (X.act t.1).app (a.val t.2.val t.2.property),
    fun u t => (congrArg (X.act t.1).app (a.natural u t.2.val t.2.property)).trans
      ((X.act t.1).natural u _)⟩
  natural f t := (X.comp f t.1 _).symm

theorem tensor_mono (x : C.Obj) (h : Pasting.Below U V) :
    Mono ((represented x).vary h.embed) := by
  rintro y n ⟨v,t⟩ ⟨v',t'⟩ e
  have r := congrArg Prod.fst e
  exact Prod.ext r
    (Subtype.ext (congrArg (fun z => z.2.val) e))

theorem trivial (h : ∀ {A B : Pre C} (j : Transform A B), Mono j → Lifts j p) (x : C.Obj) :
    Pasting.TrivialFibration (p.val x) := by
  intro K U V i a b e
  have sq : (along x a).thenMap p = ((represented x).vary i.embed).thenMap (along x b) :=
    Transform.ext fun _ _ t => (p.natural t.1 _).trans
      (congrArg (Y.act t.1).app (Pasting.val_eq e t.2.val t.2.property))
  obtain ⟨w,l,r⟩ := h _ (tensor_mono x i) _ _ sq
  refine ⟨⟨fun t g => (w.val x).app (C.unit x,⟨t,g⟩),
    fun u t g => (w.val x).natural u (C.unit x,⟨t,g⟩)⟩,?_,?_⟩
  · exact PartialMap.ext fun t g =>
      (apply_eq l (x := x) (C.unit x,⟨t,g⟩)).trans (X.ident _)
  exact PartialMap.ext fun t g =>
    (apply_eq r (x := x) (C.unit x,⟨t,g⟩)).trans (Y.ident _)

end Bounded.Monos
end
end WeakUnits.Theta
