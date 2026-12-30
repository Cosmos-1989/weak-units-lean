module
public import WeakUnits.CompositionClasses

@[expose] public section

/-! # Aligning the realized composition with the simplicial table -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}

def agreement {C : Cat} {P Q R : Pre C} (f : Transform P Q)
    (g : Transform P R) (u : Transform Q R) : Prop :=
  Same (f.thenMap u) g

theorem descend {C : Cat} {P Q R X : Pre C} {f : Transform P Q} {g : Transform P R}
    {u : Transform Q R} (v : Transform X P) (e : ∀ t, HEquiv (v.val t))
    (k : InjectiveFibrant R)
    (a : agreement (v.thenMap f) (v.thenMap g) u) : agreement f g u :=
  (Entire.into_equiv e k).one a

theorem closed (r : U.Recursive) (D : Binary h U a) : Closed h U.marks a :=
  (diagram_iff r).mp D.toDiagram

theorem triangle_class (i j k : A.X a) :
    let t := table h (closed r D)
    agreement ((t.fst i j k).pair (t.snd i j k)) (t.out i j k) (multiply D i j k) := by
  intro t
  apply descend (triangle r i j k) (triangle_equiv r i j k (closed r D))
    (Realization.complete _).fibrant.injective
  change agreement (((triangle r i j k).thenMap (t.fst i j k)).pair
    ((triangle r i j k).thenMap (t.snd i j k))) _ _
  unfold t
  rw [triangle_fst,triangle_snd,triangle_out]
  exact strict_map D i j k

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
