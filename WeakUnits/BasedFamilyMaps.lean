module
public import WeakUnits.NullaryStringFibre

@[expose] public section

/-! # Weak maps of based families are detected just on their total spaces -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}

theorem tested_total (f : M.Hom N) :
    Family.Weak f ↔ HEquiv f.base ∧ Theory.Pointwise f.val := by
  apply and_congr_right
  intro k
  apply forall_congr'
  intro i
  have e : HEquiv (((tuples C).map f.base).val i) :=
    power_equiv (S := M.parameter) (T := N.parameter) k i.1
  have b : KanObject (Power (Bundle.objects M) i.1) := power_kan M.parameter i.1
  have d : KanObject (Power (Bundle.objects N) i.1) := power_kan N.parameter i.1
  have h := f.square i
  exact ⟨fun w => Pasting.MappingPath.by_fibres (M.proj.val i) (N.proj.val i)
    (g := ((tuples C).map f.base).val i) (fun t => congrArg (fun a => Map.app a t) h) (M.kan i) (N.kan i) b d e w,
    fun w x => Pasting.Over.equiv (M.proj.val i) (N.proj.val i)
      (g := ((tuples C).map f.base).val i) (fun t => congrArg (fun a => Map.app a t) h)
      (x := x) rfl (M.kan i) (N.kan i) b d w e⟩

theorem object_square (f : M.Hom N) (x : C.Obj) :
    (f.val.val (0,x)).thenMap (objectMap N x) = (objectMap M x).thenMap f.base :=
  Map.ext fun t => congrFun (congrArg (fun a => Map.app a t) (f.square (0,x))) 0

theorem based_total (s : Based M) (t : Based N) (f : M.Hom N) :
    Family.Weak f ↔ Theory.Pointwise f.val :=
  (tested_total f).trans ⟨And.right,fun h => ⟨HEquiv.cancel_left (objects_weak s C.pt)
    ((congrArg HEquiv (object_square f C.pt)).mp ((h _).comp (objects_weak t _))),h⟩⟩

theorem based_iff (f : M.Hom N) (h : Family.Weak f) : Based M ↔ Based N := by
  apply forall_congr'
  intro x
  have w := ((tested_total f).mp h).2 (0,x)
  have b : HEquiv (((tuples C).map f.base).val (0,x)) :=
    power_equiv (S := M.parameter) (T := N.parameter) h.1 0
  have e := congrArg HEquiv (f.square (0,x))
  exact ⟨fun u => HEquiv.cancel_left w (e.mpr (u.comp b)),
    fun u => HEquiv.cancel_right b (e.mp (w.comp u))⟩

end
end WeakUnits.Theta.Positive.Rect.Algebra
