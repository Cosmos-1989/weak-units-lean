module
public import WeakUnits.StringLifting

@[expose] public section

/-! # Strings of composable edges form a Kan complex for fibrant sources -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

variable {r : Nat}

namespace StringDiagram
variable {P Q R : StringDiagram r}

theorem kan (p : KanObject P.points) (q : ∀ i, KanFibration (P.src i)) :
    KanObject P.strings := by
  intro K U V u k z
  let s (j) := z.post (P.vertex j)
  let D (j) := {v : PartialMap V P.points // v.restr u = s j}
  let A (i : Fin r) (x : D i.castSucc) (y : D i.succ) := ∃ w : PartialMap V (P.edge i),
    w.restr u = z.post (P.column i) ∧ w.post (P.src i) = x.val ∧ w.post (P.dst i) = y.val
  obtain ⟨a,d⟩ := p u k (s 0)
  have inc (i) (x : D (Fin.castSucc i)) : ∃ y, A i x y := by
    obtain ⟨w,l,v⟩ := q i u k (z.post (P.column i)) x.val
      ((PartialMap.ext fun t h => (z.val t h).left i).trans x.property.symm)
    exact ⟨⟨w.post (P.dst i),PartialMap.ext fun t h =>
      (congrArg (P.dst i).app (val_eq l t h)).trans ((z.val t h).right i)⟩,w,l,v,rfl⟩
  obtain ⟨g,o⟩ := successively (D := D) A ⟨a,d⟩ inc
  let w := fun i => (o i).choose
  have e := fun i => (o i).choose_spec
  exact ⟨⟨fun x l => ⟨fun i => (g i).val.val x l,fun i => (w i).val x l,
      fun i => val_eq (e i).2.1 x l,fun i => val_eq (e i).2.2 x l⟩,
    fun v x l => Entry.ext (fun i => (g i).val.natural v x l) (fun i => (w i).natural v x l)⟩,
    PartialMap.ext fun x l => Entry.ext (fun i => val_eq (g i).property x l)
      (fun i => val_eq (e i).1 x l)⟩


end StringDiagram
end WeakUnits.Pasting
