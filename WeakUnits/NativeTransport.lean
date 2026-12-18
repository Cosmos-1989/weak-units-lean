module
public import WeakUnits.NativeEquivalence
public import WeakUnits.NativeRestriction
public import WeakUnits.BinaryPresentation
public import WeakUnits.RealizationCover

@[expose] public section

/-! # Transporting presentations across the marked isomorphisms of positive diagrams -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native


open Labels (FamilyOf)
open Disks (globes)
open Assembly (Realized succeeds)

namespace Image
variable {F : Family S n} {N : System S (site n)} {G : Grids F} (u : Image N G)
    (D : FamilyOf N) (E : ∀ a, Marking (globes n) (G.diagrams a))

def Respects :=
  ∀ a i t, (D a).has i t ↔ (E a).has i (((u.map a).val _).app t)

variable {u D E} (r : u.Respects D E)

theorem weak (u : Image N G) (a : B) : (u.map a).Weak := by
  intro x
  exact Pasting.HEquiv.of_iso ⟨(u.map a).val x,(u.inverse a).val x,
    fun t => congrArg (fun p => (Mor.val p x).app t) (u.left a),
    fun t => congrArg (fun p => (Mor.val p x).app t) (u.right a)⟩

include r

def asMarked (a : B) : Marking.Hom (D a) (E a) :=
  ⟨u.map a,fun i t => (r a i t).mp⟩

theorem covers (a : B) : (asMarked r a).Covers := by
  intro i v k
  have w : ((u.map a).val _).app (((u.inverse a).val _).app v) = v :=
    congrArg (fun p => (Mor.val p ((globes n).upper i)).app v) (u.right a)
  exact ⟨_,(r a i _).mpr ((congrArg ((E a).has i) w).mpr k),w⟩

theorem transport {X : Pre (theta n)} {p : Mor (G.diagrams a) (restrict (site n) X)}
    (l : Realized (E a) p) : Realized (D a) ((u.map a).seq p) := by
  obtain ⟨v,s⟩ := (Assembly.realized_iff _ _ l.1).mp l
  exact (Assembly.realized_iff _ _ l.1).mpr
    ⟨_,(Realization.cover_test (asMarked r a) p v (covers r a) (u.weak a)).mpr s⟩

end Image
end Native
end
end WeakUnits.Cells
