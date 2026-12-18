module
public import WeakUnits.Coreflection

@[expose] public section

/-! # Detecting squares in the relative nerve using only vertices and single arrows -/
namespace WeakUnits.Coreflection
open Ordinary CutMaps Rezk Tamsamani
universe u v w z
variable {D : Ordinary.Relative.{w,z}} {F G : RelFun D D}

namespace Recovery
open CutMaps.Nerve (ordinal)
abbrev Block (D : Ordinary.Relative) (m n : Nat) := Grid D (ordinal m) (ordinal n)
variable (one : ∀ x, D.weak (D.one x))

def vertex (x : D.Obj) : Block D 1 0 :=
  ⟨{ atPos := fun _ _ => x
     act := fun _ _ => D.one x
     unit := fun _ _ => rfl
     law := fun _ _ _ _ => D.left _ },fun _ _ => one _⟩

variable (e : Edge D)

def pos : Bool → D.Obj
  | false => e.a
  | true => e.b

def side : ∀ i j : Bool, (i = true → j = true) → D.Hom (pos e i) (pos e j)
  | false,false,_ => D.one _
  | false,true,_ => e.arrow
  | true,true,_ => D.one _
  | true,false,h => False.elim (Bool.false_ne_true (h rfl))

theorem side_id (i : Bool) : side e i i id = D.one _ := by cases i <;> rfl

theorem side_mul (i j k : Bool) (p : i = true → j = true) (q : j = true → k = true) :
    D.mul (side e i j p) (side e j k q) = side e i k (fun h => q (p h)) := by
  cases i <;> cases j <;> cases k <;> try solve | simp at p q
  · exact D.left _
  · exact D.left _
  · exact D.right _
  · exact D.left _

def horizontal : Block D 1 1 :=
  ⟨{ atPos := fun _ i => pos e (time.app i)
     act := fun _ k => side e _ _ (time.mono k)
     unit := fun _ i => side_id e (time.app i)
     law := fun _ _ p q => side_mul e _ _ _ (time.mono p) (time.mono q) },
    fun _ i => Eq.mpr (congrArg (fun f => D.weak f) (side_id e (time.app i))) (one _)⟩

inductive Square : Edge D → Edge D → Edge D → Edge D → Prop
  | mk {a b c d : D.Obj} (p : D.Hom a b) (q : D.Hom b d)
      (r : D.Hom a c) (s : D.Hom c d) (h : D.mul p q = D.mul r s) :
      Square ⟨a,b,p⟩ ⟨b,d,q⟩ ⟨a,c,r⟩ ⟨c,d,s⟩

theorem Square.eq {a b c d : D.Obj} {p : D.Hom a b} {q : D.Hom b d}
    {r : D.Hom a c} {s : D.Hom c d}
    (h : Square (D := D) ⟨a,b,p⟩ ⟨b,d,q⟩ ⟨a,c,r⟩ ⟨c,d,s⟩) : D.mul p q = D.mul r s := by
  cases h with | mk _ _ _ _ h => exact h

def row (A : Block D 0 1) : Edge D :=
  ⟨_,_,A.val.act (s := (0 : Fin 1)) (t := (0 : Fin 1)) (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (Fin.le_refl _) (show (0 : Fin 2) ≤ 1 by decide)⟩

def column (A : Block D 1 0) : Edge D :=
  ⟨_,_,A.val.act (s := (0 : Fin 2)) (t := (1 : Fin 2)) (i := (0 : Fin 1)) (j := (0 : Fin 1))
    (show (0 : Fin 2) ≤ 1 by decide) (Fin.le_refl _)⟩

theorem rectangle (A : Block D 1 1) : Square
    (row (pull (ordinalMap (Delta.point 0)) (same _) A))
    (column (pull (same _) (ordinalMap (Delta.point 1)) A))
    (column (pull (same _) (ordinalMap (Delta.point 0)) A))
    (row (pull (ordinalMap (Delta.point 1)) (same _) A)) :=
  .mk _ _ _ _ ((A.val.law _ _ _ _).trans (A.val.law _ _ _ _).symm)

end Recovery
end WeakUnits.Coreflection
