module
public import WeakUnits.UnitalSegal

@[expose] public section

/-! # Homwise equivalences and essential surjectivity for outer positive diagrams -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Boundary (under Tests Good)
open Pasting (StringDiagram)
variable {X Y : Pre (wreath C)} {Q : Space (outer C)} {B₀ : Support C}

variable (f : Mor P Q)
def send (f : Mor P Q) (a : Obj P) : Obj Q := (f.val (pt C)).app a

def onNodes (S : Shape C) (z : Points P S) :
    Map (atNodes P S z).toSimp (atNodes Q S (fun i => send f (z i))).toSimp :=
  Pasting.Over.map (nodes P S) (nodes Q S) (f := f.val S)
    (g := Pasting.Families.map (fun _ => f.val (pt C)))
    (fun t => funext fun i => (f.natural (atPoint S i) (bright (fromPoint _)) t).symm) rfl

def DK (f : Mor P Q) : Prop :=
  (∀ y : Obj Q, ∃ x : Obj P, (Q.obj (pt C)).cls (send f x) = (Q.obj (pt C)).cls y) ∧
    ∀ S z, HEquiv (onNodes f S z)

variable {f}
theorem DK.comp {R : Space (outer C)} {g : Mor Q R} (d : DK f) (l : DK g) : DK (f.seq g) := by
  refine ⟨?_,fun S z => (d.2 S z).comp (l.2 _ _)⟩
  intro y
  obtain ⟨a,u⟩ := l.1 y
  obtain ⟨b,w⟩ := d.1 a
  exact ⟨b,(congrArg (g.val _).components w).trans u⟩

include k in
theorem DK.of_weak (l : Fibrant Q) (h : f.Weak) : DK f := by
  have u : KanObject (P.obj (pt C)) := Probes.object_kan k _
  have v : KanObject (Q.obj (pt C)) := Probes.object_kan l _
  exact ⟨(h _).onto,fun S z => Pasting.Over.equiv (nodes P S) (nodes Q S)
    (f := f.val S) (g := Pasting.Families.map (fun _ => f.val (pt C))) (x := z)
    (fun t => funext fun i => (f.natural (atPoint S i) (bright (fromPoint _)) t).symm) rfl
    (nodes_kan k S) (nodes_kan l S) (Pasting.Families.kan fun _ => u)
    (Pasting.Families.kan fun _ => v) (h S)
    (Pasting.Families.equiv (f := fun _ : Vtx S.len => f.val (pt C)) (fun _ => h _)
      (fun _ => u) (fun _ => v))⟩

theorem DK.of_full {p : Transform X Y} (e : Outer.DK.Essential p)
    (h : Change.FixedEquiv p) : DK (arrow (outer C) p) := ⟨e,h⟩

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
