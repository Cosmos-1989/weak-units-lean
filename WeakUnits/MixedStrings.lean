module
public import WeakUnits.MixedSystems
public import WeakUnits.BinaryPresentation

@[expose] public section

variable {width : Nat}

/-! # Restriction commutes with collecting hom systems -/
namespace WeakUnits.Cells.Native.Labels
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Disks (globes)
open Realization (insert realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
open Arrays (LayerTest)
noncomputable section
namespace Mixed
variable {I : Type} {d n : Nat} {h : d < width}


variable (r : I → Piece h n)

variable {i : I} {X Y : Theta.Shape (theta n)} {t : (theta n).Obj}

def unpack (v : String (collect r) i X) : String (r i).K (r i).a X :=
  ⟨v.node,v.cell⟩

def pack (i : I) (v : String (r i).K (r i).a X) : String (collect r) i X :=
  ⟨v.node,v.cell⟩

theorem read (v : String (collect r) i X) {l u : Nat} (g : l < u) (k : u ≤ X.len)
    (e : String.Pick (site n) X t l u) :
    v.read h l u g k e = (unpack r v).read h l u g k e := by
  induction g with
  | refl =>
    rw [String.singleton,String.singleton]
    rfl
  | @step m p ih =>
    rw [String.snoc _ _ p,String.snoc _ _ p]
    exact congrArg (fun s => ((collect r).atShape t).op (high h _ _ _) s
      (v.entry ⟨m,k⟩ (e _ (Nat.le_of_lt p) (Nat.lt_succ_self m))))
      (ih (Nat.le_of_lt k) (e.clip (Nat.le_refl _) (Nat.le_succ _)))

theorem along (g : Theta.Hom X Y) (w : (site n).step.has g) (v : String (collect r) i Y) :
    unpack r (v.along h g w) = (unpack r v).along h g w := by
  refine String.ext (fun _ _ => rfl) ?_
  intro j
  exact heq_of_eq (read r v (w.1.step j) (g.outer.bound _ j.isLt) (String.picked g w j))

def projection (i : I) :
    Mor ((extend h (collect r)).space i) ((extend h (r i).K).space (r i).a) :=
  ⟨fun _ => ⟨unpack r,fun _ _ => rfl⟩,fun g w v => along r g w v⟩

theorem at_bead {b : (objects r).Ends} (v : ((collect r).atShape t).X b) :
    unpack r (String.bead (N := collect r) (x := t) v) =
      String.bead (N := (r b.wall).K) (x := t) (b := wall r b) v := by
  refine String.ext ?_ ?_
  · intro k p
    cases k <;> rfl
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

end Mixed
end
end WeakUnits.Cells.Native.Labels
