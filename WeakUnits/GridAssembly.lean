module
public import WeakUnits.PowerPresentations
public import WeakUnits.RowDecomposition
public import WeakUnits.HomLabelling

@[expose] public section

/-! # The sum of simultaneous hom products maps naturally to the positive horizontal row -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along)
open Theta.Positive.Rect (block)
open Pasting (Simp Map Arrow HEquiv)
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

section
variable {directions : Nat} {S : Signature B d directions} {A : Layer S}

abbrev Points (A : Layer S) (l : I → B) := ∀ i, A.X (l i)
abbrev Tags (A : Layer S) (l : I → B) (k : Nat) := Fin (k+1) → Points A l

abbrev bounds (s : Tags A l k) (w : I × Fin k) : A.Ends :=
  ⟨_,s w.2.castSucc w.1,s w.2.succ w.1⟩

end

abbrev slots (s : Tags A l k) := prod (fun w => G.diagrams (bounds l s w))

abbrev selected := prod (fun i => (M.select G h).diagrams (l i))

def buildGrid (s : Tags A l k) (v : ((M.slots G l s).obj x).obj r)
    (i : I) : M.Grid G (l i) (block k x) where
  obj a b := s ⟨a,Nat.lt_succ_of_le b⟩ i
  col j := v (i,j)

def assembleGrid (s : Tags A l k) (v : ((M.slots G l s).obj x).obj r) :
    ((M.selected G h l).obj (block k x)).obj r :=
  fun i => ⟨_,(M.buildGrid G l s v i).valid M G h⟩

theorem vertex_assembly (s : Tags A l k) (v : ((M.slots G l s).obj x).obj r)
    (i : I) (j : Fin (k+1)) :
    (F.nerve (l i)).res (Strings.vertex (block k x) j.val (Nat.le_of_lt_succ j.isLt))
      (M.assembleGrid G h l s v i).val = M.val (s j i) :=
  (F.spine_at (l i)).obj ((M.buildGrid G l s v i).strip M G) _ _

theorem column_assembly (s : Tags A l k) (v : ((M.slots G l s).obj x).obj r)
    (i : I) (j : Fin k) :
    (F.nerve (l i)).res (column (block k x) j) (M.assembleGrid G h l s v i).val =
      (v (i,j)).val.val :=
  (F.spine_at (l i)).col ((M.buildGrid G l s v i).strip M G) j

def combine (k : Nat) :
    Mor (sum (M.slots G l (k := k))) (horizontal (M.selected G h l) k) where
  val _ := ⟨fun t => M.assembleGrid G h l t.1 t.2,fun _ _ => rfl⟩
  natural := by
    intro x y r f u t
    funext i
    apply Subtype.ext
    symm
    apply (F.spine_at (l i)).one
    apply Strip.ext
    · intro j b
      let a : Fin (k+1) := ⟨j,Nat.lt_succ_of_le b⟩
      exact ((F.nerve _).comp _ (expandMap f k) _).trans
        ((congrArg (fun g => (F.nerve _).res g _) (Theta.Positive.Row.here f a)).trans
          ((M.vertex_assembly G h l t.1 t.2 i a).trans (M.vertex_assembly G h l t.1 (((M.slots G l t.1).act f u).app t.2) i a).symm))
    intro j
    exact ((F.nerve _).comp (column (block k x) j) (expandMap f k) _).trans
      ((congrArg (fun g => (F.nerve _).res g _) (Theta.Positive.Row.column_square f j)).trans
        (((F.nerve _).comp (up f) _ _).symm.trans
          ((congrArg ((F.nerve _).res (up f)) (M.column_assembly G h l t.1 t.2 i j)).trans
            (M.column_assembly G h l t.1 (((M.slots G l t.1).act f u).app t.2) i j).symm)))

end Mark
end
end Family
end WeakUnits.Cells
