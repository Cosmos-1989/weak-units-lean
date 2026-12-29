module
public import WeakUnits.SegalStringMaps
public import WeakUnits.RelativeFibreTest
public import WeakUnits.FixedMapFibration
public import WeakUnits.RowStraighteningEquiv

@[expose] public section

/-! # The nullary condition detects the space of objects in any inner degree -/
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

def Based (M : Bundle C) := ∀ x, HEquiv (M.proj.val (0,x))

open Pasting.Fillers (Acyclic)

theorem empty_product {I : Type} (D : Rows C I) (z : Verts I 0) (x : C.Obj) :
    Acyclic ((D.links z).obj x) := by
  intro K U f
  exact ⟨⟨fun _ i => Fin.elim0 i,fun _ _ => funext fun i => Fin.elim0 i⟩,
    fun _ _ => funext fun i => Fin.elim0 i⟩

theorem segal_based (s : (Bundle.rows M).Segal) : Based M := by
  intro x
  apply HEquiv.of_trivial
  apply Pasting.Fillers.FixedMaps.by_fibres (M.kan (0,x))
  intro z
  obtain ⟨g,l,r⟩ := s (n := 0) z x
  exact Acyclic.transfer (empty_product (Bundle.rows M) z x)
    ((Bundle.rows M).kan z x) (p := g) ⟨(((Bundle.rows M).spine z).val x),r,l⟩

theorem based_trivial (h : Based M) (x : C.Obj) : TrivialFibration (M.proj.val (0,x)) :=
  KanFibration.of_equivalence (M.kan _) (h x)

def single (S : Simp) : SimpIso (Power S 0) S where
  to := Pasting.Families.atCoord _ 0
  inv := ⟨fun t _ => t,fun _ _ => rfl⟩
  left t := funext fun i => congrArg t (Subsingleton.elim (α := Fin 1) 0 i)
  right _ := rfl

def objectMap (M : Bundle C) (x : C.Obj) :
    Map (M.space.obj (0,x)) (Bundle.objects M) :=
  (M.proj.val (0,x)).thenMap (single _).to

theorem objects_weak (h : Based M) (x : C.Obj) : HEquiv (objectMap M x) :=
  (h x).comp (HEquiv.of_iso (single _))

theorem in_zero (M : Bundle C) (a : C.hom x y) :
    (M.space.act (x := (0,x)) (y := (0,y)) (Arrow.ident 0,a)).thenMap (objectMap M x) =
      objectMap M y :=
  Map.ext fun t => congrFun
    (M.proj.natural (x := (0,x)) (y := (0,y)) (Arrow.ident 0,a) t) 0

theorem based_globular (h : Based M) : Fixed.Globular (rows M.space) :=
  fun x => HEquiv.cancel_right (objects_weak h x)
    ((congrArg HEquiv (in_zero M (C.last x))).mpr (objects_weak h _))

end
end WeakUnits.Theta.Positive.Rect.Algebra
