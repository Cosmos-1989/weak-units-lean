module
public import WeakUnits.StringEquivalence
public import WeakUnits.FibrantDensity

@[expose] public section

/-! # The spine of a relative diagram remembers its common base automatically -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (StringDiagram SimpIso KanFibration KanObject TrivialFibration HEquiv Sub)
open Pasting.Over.Fields (Record)
variable {X Y : Pre (wreath C)} {R : Shape C} {U V₁ : Sub K} {i : Pasting.Below U V₁}
    {A : Boundary (restrict W.step X) Z} {S : Support C} {J : Columns R}

def graph (X : Pre (wreath C)) (R : Shape C) : StringDiagram R.len where
  points := X.obj (pt C)
  edge i := X.obj (susp (R.slot i))
  src _ := X.act (Strings.source _)
  dst _ := X.act (Strings.target _)

def graphMap (p : Transform X Y) (R : Shape C) : (graph X R).Hom (graph Y R) where
  base := p.val _
  arrow _ := p.val _
  left _ _ := (p.natural _ _).symm
  right _ _ := (p.natural _ _).symm

variable (A)

theorem one_key (q : (graph X R).Entry n) (j : Fin (R.len+1)) :
    (A.proj (pt C)).app (q.vertex j) = (A.proj (pt C)).app (q.vertex 0) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (A.proj (pt C)).app (q.right j).symm).trans
      ((A.fixed (Strings.target _) (vertex_mem _ _ _) (q.column j)).trans
        ((A.fixed (Strings.source _) (vertex_mem _ _ _) (q.column j)).symm.trans
          ((congrArg (A.proj (pt C)).app (q.left j)).trans ih)))

def strings (R : Shape C) : SimpIso (A.spans R).space (graph X R).strings where
  to :=
    { app := fun t =>
        ⟨t.key.item,t.item,fun j => congrArg Pair.left (t.fits j),fun j => congrArg Pair.right (t.fits j)⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun q => ⟨⟨_,q.vertex,one_key A q⟩,q.column,fun j => Pair.ext (q.left j) (q.right j)⟩
      natural := fun u q => Record.ext (Record.ext ((A.proj _).natural u (q.vertex 0))
        (fun _ => rfl)) (fun _ => rfl) }
  left t := Record.ext (Record.ext (t.key.fits 0) (fun _ => rfl)) (fun _ => rfl)
  right _ := rfl

theorem firstKan (h : KanFibration (A.proj (pt C))) : KanFibration A.fstEnd := by
  intro K U V i w p q e
  let d : PartialMap U (X.obj (pt C)) :=
    ⟨fun x h => (p.val x h).right,fun u x h => congrArg Pair.right (p.natural u x h)⟩
  obtain ⟨t,j,r⟩ := h i w d (q.post (A.proj _)) (PartialMap.ext fun x l =>
    (p.val x l).atRight.trans (((p.val x l).atLeft).symm.trans
      (congrArg (A.proj _).app (Pasting.val_eq e x l))))
  exact ⟨⟨fun x l => ⟨_,q.val x l,t.val x l,rfl,Pasting.val_eq r x l⟩,
    fun u x l => Pair.ext (q.natural u x l) (t.natural u x l)⟩,
    PartialMap.ext fun x l => Pair.ext (Pasting.val_eq e x l).symm (Pasting.val_eq j x l),rfl⟩
end
end Boundary
end Positive
end WeakUnits.Theta
