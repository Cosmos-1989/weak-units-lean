module
public import WeakUnits.StringValues

@[expose] public section

/-! # Invariance of the concrete product test, including the nullary product -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

namespace Rows
variable {I J : Type} {D : Rows C I} {E : Rows C J} {r : I → J}
open Unital.Extension.Pin (unitStep)

def Mor.edges (f : Mor D E r) (z : Verts I n) :
    Transform (D.links z) (E.links (r ∘ z)) :=
  Assembly.gather fun i =>
    (Assembly.project (fun i => D.obj (edge z i)) i).thenMap (f.val (edge z i))

theorem Mor.spine_square (f : Mor D E r) (z : Verts I n) :
    (D.spine z).thenMap (f.edges z) = (f.val z).thenMap (E.spine (r ∘ z)) :=
  Transform.ext fun x _ t => funext fun i =>
    SmallObject.apply_eq (x := x) (f.natural (unitStep i).val z) t

theorem Mor.edges_weak {f : Mor D E r} (z : Verts I n)
    (h : ∀ i x, HEquiv ((f.val (edge z i)).val x)) (x : C.Obj) :
    HEquiv ((f.edges z).val x) :=
  Pasting.Families.equiv (f := fun i => (f.val (edge z i)).val x)
    (fun i => h i x) (fun _ => D.kan _ _) (fun _ => E.kan _ _)

theorem Mor.Weak.segalAt {f : Mor D E r} (h : f.Weak) (z : Verts I n) :
    D.SegalAt z ↔ E.SegalAt (r ∘ z) := by
  apply forall_congr'
  intro x
  have l := Mor.edges_weak (f := f) z (fun _ => h _) x
  have e : ((D.spine z).val x).thenMap ((f.edges z).val x) =
      ((f.val z).val x).thenMap ((E.spine (r ∘ z)).val x) :=
    congrArg (fun t => Transform.val t x) (f.spine_square z)
  exact ⟨fun w => HEquiv.cancel_left (h _ _) ((congrArg HEquiv e).mp (w.comp l)),
    fun w => HEquiv.cancel_right l ((congrArg HEquiv e).mpr ((h _ _).comp w))⟩

theorem Mor.Weak.pull {f : Mor D E r} (h : f.Weak) (p : E.Segal) : D.Segal :=
  fun z => (h.segalAt z).mpr (p _)

theorem Mor.Weak.of_edges {f : Mor D E r} (a : D.Segal) (b : E.Segal)
    (e : ∀ (z : Verts I 1) x, HEquiv ((f.val z).val x)) : f.Weak := by
  intro n z x
  have h := (a z x).comp (Mor.edges_weak (f := f) z (fun _ => e _) x)
  exact HEquiv.cancel_right (b (r ∘ z) x)
    ((congrArg HEquiv (congrArg (fun t => Transform.val t x) (f.spine_square z))).mp h)

end Rows

end
end WeakUnits.Theta.Positive.Rect.Algebra
