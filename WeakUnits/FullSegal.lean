module
public import WeakUnits.ObjectPart
public import WeakUnits.CompleteHoms

@[expose] public section

/-! # The full restriction to a union of object components is injective Segal -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace ObjectPart
open Pasting (Sub)
open Pasting.ComponentsOf (Closed detect)
noncomputable section
variable (U : Sub (X.obj C.pt))

open SmallObject Entire
theorem extend_maps {f : Transform Y Z} (k : TrivialFibration (f.into X))
    (s : ∀ m, Function.Surjective (@(f.val C.pt).app m)) : SmallObject.Extends f (obj U) := by
  intro b
  obtain ⟨l⟩ := Pasting.TrivialFibration.contracts k
  let a := b.thenMap (incl U)
  let v := Transform.forget (l.sectionMap.app a.plain)
  have e : f.thenMap v = a := congrArg Transform.forget (l.right a.plain)
  have h : ∀ {m} (t : (Z.obj C.pt).obj m), U.has ((v.val _).app t) := by
    intro m t
    obtain ⟨x,rfl⟩ := s m t
    exact (congrArg U.has (congrArg (fun j => (Transform.val j C.pt).app x) e)).mpr
      (at_point U ((b.val _).app x))
  exact ⟨factor U v h,ext U e⟩

theorem all_vertices {S : Support C} {z : Shape C}
    (g : (wreath C).hom (wreath C).pt z) :
    (S.wreathSystem.core z).has (x := (wreath C).pt) g := by
  refine (S.wreathSystem.core_iff g).mpr ⟨_,_,_,pt_globe S,?_,(wreath C).left g⟩
  rw [point_repr g]
  exact vertex_inert S _ _

theorem segal {S : Support C} {T : Pre (wreath C)} (U : Sub (T.obj (wreath C).pt))
    (h : Closed U) (k : SegalFibrant S.wreathSystem T) : SegalFibrant S.wreathSystem (obj U) := by
  apply Core.criterion S.wreathSystem (injective U h k.injective)
  intro x n
  apply extend_maps U (Core.valid _ k x n)
  intro m t
  exact ⟨⟨t,.inl ⟨⟨t.1.val,all_vertices (S := S) t.1.val⟩,rfl⟩⟩,rfl⟩

end
end ObjectPart

end Positive
end WeakUnits.Theta
