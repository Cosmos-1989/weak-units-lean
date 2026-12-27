module
public import WeakUnits.RecursiveComparison
public import WeakUnits.GridStep

@[expose] public section

/-! # Simultaneous products of positive nerves and their row decomposition -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}

    {h : d < directions} {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

namespace Joint
open Family.Mark (Tags Points bounds jointTarget UnitPath)
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along slice)
open Theta.Positive.Rect (block)
open Pasting (Simp Arrow HEquiv)
open Outer (arr dom cod one)
open Unital.Change (chosen obj forget atV)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)} {U : FamilyOf (n := n+1) (extend h N)}

variable (N)
abbrev slots (s : Tags A l k) := prod (fun w => N.space (bounds l s w))

abbrev joint (h : d < directions) := prod (fun i => (extend h N).space (l i))

def assemble (s : Tags A l k) (v : ((slots N l s).obj x).obj r)
    (i : I) : String N (l i) (block k x) where
  node a b := s ⟨a,Nat.lt_succ_of_le b⟩ i
  cell j := v (i,j)

def separate (h : d < directions) (v : ((joint N l h).obj (block k x)).obj r) :
    ((sum (slots N l (k := k))).obj x).obj r :=
  ⟨fun j i => (v i).node j.val (Nat.le_of_lt_succ j.isLt),fun w => (v w.1).cell w.2⟩

def combine (h : d < directions) (k : Nat) :
    Mor (sum (slots N l (k := k))) (horizontal (joint N l h) k) where
  val _ := ⟨fun v => assemble N l v.1 v.2,fun _ _ => rfl⟩
  natural := by
    intro x y r f u v
    funext i
    refine String.ext (fun _ _ => rfl) ?_
    intro j
    exact heq_of_eq ((assemble N l v.1 v.2 i).singleton h (x := x)
      (l := j.val) j.isLt
        (String.picked _ (Arrays.admissible (Row.ord.one k) u) j)).symm

theorem combine_weak (h : d < directions) (k : Nat) : (combine N l h k).Weak :=
  fun _ => HEquiv.of_iso ⟨_,⟨fun v => separate N l h v,fun _ _ => rfl⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem column (h : d < directions) (s : Tags A l k) (v : ((slots N l s).obj x).obj r)
    (w : I × Fin k) :
    (assemble N l s v w.1).along h (Strings.column (block k x) w.2)
      (Boundary.column_mem (site n) _ _) = String.bead (N := N) (b := bounds l s w) (v w) := by
  apply String.ext
  · intro j b
    change j ≤ 1 at b
    cases j with
    | zero => rfl
    | succ j =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ b)
      rfl
  · intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact heq_of_eq (((assemble N l s v w.1).singleton h (l := w.2.val) (x := x) w.2.isLt
      (String.picked _ (Boundary.column_mem (site n) (block k x) w.2) (0 : Fin 1))).trans
      (N.unit (v w)))

end Joint

end Labels
end Native
end
end WeakUnits.Cells
