module
public import WeakUnits.StringDiagrams

@[expose] public section

/-! # Lifting a composable string successively at the source of each edge -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

variable {r : Nat}

namespace StringDiagram
variable {P Q R : StringDiagram r}

theorem successively {D : Fin (r+1) → Type} (A : ∀ i : Fin r, D i.castSucc → D i.succ → Prop)
    (d : D 0) (l : ∀ i x, ∃ y, A i x y) :
    ∃ g : ∀ i, D i, ∀ i, A i (g i.castSucc) (g i.succ) := by
  let t (i : Fin r) (x : D i.castSucc) := (l i x).choose
  refine ⟨Fin.induction d t,fun i => ?_⟩
  dsimp only
  rw [Fin.induction_succ]
  exact (l _ _).choose_spec

namespace Hom
variable (f : Hom P Q)

theorem trivial (a : TrivialFibration f.base) (b : ∀ i, TrivialFibration (f.based i)) :
    TrivialFibration f.map := by
  intro K U V u p q e
  let s (j) := p.post (P.vertex j)
  let t (j) := q.post (Q.vertex j)
  let D (j) := {v : PartialMap V P.points // v.restr u = s j ∧ v.post f.base = t j}
  let A (i : Fin r) (x : D i.castSucc) (y : D i.succ) := ∃ w : PartialMap V (P.edge i),
    w.restr u = p.post (P.column i) ∧ w.post (f.arrow i) = q.post (Q.column i) ∧
      w.post (P.src i) = x.val ∧ w.post (P.dst i) = y.val
  obtain ⟨z,h,l⟩ := a u (s 0) (t 0)
    (PartialMap.ext fun x g => congrArg (fun d => Entry.vertex d 0) (val_eq e x g))
  have inc (i) (x : D (Fin.castSucc i)) : ∃ y, A i x y := by
    obtain ⟨w,d,v,j⟩ := Fork.lift (f := Q.src i) (g := f.base) (e := f.left i)
      (b i) u (p.post (P.column i)) (q.post (Q.column i)) x.val
      ((PartialMap.ext fun t h => (q.val t h).left i).trans x.property.2.symm)
      (PartialMap.ext fun t h => congrArg (fun z => Entry.column z i) (val_eq e t h))
      ((PartialMap.ext fun t h => (p.val t h).left i).trans x.property.1.symm)
    refine ⟨⟨w.post (P.dst i),PartialMap.ext fun t h => ?_,PartialMap.ext fun t h => ?_⟩,w,d,v,j,rfl⟩
    · exact (congrArg (P.dst i).app (val_eq d t h)).trans ((p.val t h).right i)
    exact (f.right i _).symm.trans ((congrArg (Q.dst i).app (val_eq v t h)).trans
      ((q.val t h).right i))
  obtain ⟨g,o⟩ := successively (D := D) A ⟨z,h,l⟩ inc
  let w := fun i => (o i).choose
  have d := fun i => (o i).choose_spec
  exact ⟨⟨fun x l => ⟨fun i => (g i).val.val x l,fun i => (w i).val x l,
      fun i => val_eq (d i).2.2.1 x l,fun i => val_eq (d i).2.2.2 x l⟩,
    fun v x l => Entry.ext (fun i => (g i).val.natural v x l) (fun i => (w i).natural v x l)⟩,
    PartialMap.ext fun x l => Entry.ext (fun i => val_eq (g i).property.1 x l)
      (fun i => val_eq (d i).1 x l),
    PartialMap.ext fun x l => Entry.ext (fun i => val_eq (g i).property.2 x l)
      (fun i => val_eq (d i).2.1 x l)⟩

end Hom

end StringDiagram
end WeakUnits.Pasting
