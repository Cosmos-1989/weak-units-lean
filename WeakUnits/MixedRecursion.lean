module
public import WeakUnits.MixedProducts
public import WeakUnits.NativeZero
public import WeakUnits.SelectorProduct

@[expose] public section

variable {width : Nat}

/-! # Mixed products of recursively weak-unital strict nerves -/
namespace WeakUnits.Cells.Native.Labels
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Disks (globes)
open Realization (insert realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
open Arrays (LayerTest)
noncomputable section
namespace Mixed
variable {I : Type} {d n : Nat} {h : d < width}

structure Factor (n : Nat) where
  diagram : Space (site n)
  marked : Marking (globes n) diagram

abbrev factor {P : Space (site n)} (M : Marking (globes n) P) : Factor n := ⟨P,M⟩

def Ready (width d : Nat) : (n : Nat) → Factor n → Prop
  | 0, b => (∀ t, Pasting.KanObject (b.diagram.obj t)) ∧ (insert b.marked).Weak
  | n+1, b => ∃ (h : d < width) (p : Piece h n), factor (p.F p.a) = b ∧
      ∀ e, Ready width (d+1) n (factor (down p.F e))

theorem ground {B : Type} {S : Signature B d width} {N : System S (site 0)} (D : FamilyOf N) (a : B) :
    Ready width d 0 (factor (D a)) :=
  ⟨fun _ => Pasting.discrete_kan _,ground_equivalence D a⟩

theorem extend_ready {B : Type} {S : Signature B d width} {A : Layer S} {N : System A.next (site n)}
    {F : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down F)}
    (u : LayerTest F k) (l : ∀ b, Ready width (d+1) n (factor (down F b))) (a : B) :
    Ready width d (n+1) (factor (F a)) :=
  ⟨h,⟨B,S,A,N,a,F,k,u⟩,rfl,l⟩

theorem split (h : d < width) (v : I → Factor (n+1)) (w : ∀ i, Ready width d (n+1) (v i)) :
    ∃ r : I → Piece h n, (fun i => factor (original r i)) = v ∧
      ∀ b, Ready width (d+1) n (factor (down (marks r) b)) := by
  have p (i : I) : ∃ p : Piece h n, factor (p.F p.a) = v i ∧
      ∀ e, Ready width (d+1) n (factor (down p.F e)) := by
    obtain ⟨_,p,q,t⟩ := w i
    exact ⟨p,q,t⟩
  let r := fun i => (p i).choose
  exact ⟨r,funext fun i => (p i).choose_spec.1,fun b => (p b.wall).choose_spec.2 (wall r b)⟩

theorem all (g : d+n ≤ width) (v : I → Factor n) (u : ∀ i, Ready width d n (v i)) :
    ProductCompatible (fun i => (v i).marked) := by
  induction n generalizing I d with
  | zero =>
    exact Assembly.zero _ _ (fun i => (u i).2) (fun i => (u i).1)
      (fun _ _ => object_kan (Realization.complete _).fibrant.injective _)
  | succ n ih =>
    obtain ⟨r,rfl,p⟩ := split (d := d) (by omega) v u
    exact product r (ih (d := d+1) (by omega) (fun b => factor (down (marks r) b)) p)

theorem pair (g : d+n ≤ width) {P Q : Space (site n)} {M : Marking (globes n) P}
    {L : Marking (globes n) Q} (u : Ready width d n (factor M)) (v : Ready width d n (factor L)) :
    Selector.Compatible M L := by
  let f : Bool → Factor n := fun i => if i then factor L else factor M
  have p : ∀ i, Ready width d n (f i) := by
    intro i
    cases i
    · exact u
    exact v
  exact Selector.compatible_family _ (all g f p) false true

end Mixed
end
end WeakUnits.Cells.Native.Labels
