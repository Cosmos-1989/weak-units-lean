module
public import WeakUnits.PositiveMaps
public import WeakUnits.ChosenLayer

@[expose] public section

/-! # Selecting diagrams and restricting them along positive operators -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
open Theta.Positive
namespace Family

structure Grids (F : Family S n) where
  has : ∀ {a x}, (F.nerve a).obj x → Prop
  res : ∀ {a x y} (f : (theta n).hom x y) (t : (F.nerve a).obj y),
    (site n).has f → has t → has ((F.nerve a).res f t)
  mul : ∀ {x i a b c} (p : S.P i a b c) (r : (F.nerve a).obj x) (s : (F.nerve b).obj x),
    has r → has s → has (F.act p r s)

def Grids.all (F : Family S n) : Grids F where
  has _ := True
  res _ _ _ _ := trivial
  mul _ _ _ _ _ := trivial

/-- A layer of selected objects inside a nerve family. -/
structure Mark (F : Family S n) (A : Layer S) where
  val : ∀ {a}, A.X a → F.vertices.X a
  one : ∀ a, Function.Injective (@val a)
  mul : ∀ {i a b c} (p : S.P i a b c) u v,
    val (A.op p u v) = F.vertices.op p (val u) (val v)

namespace Mark
variable {F : Family S n} {A : Layer S} (M : Mark F A)

noncomputable def fromChoice (Q : Choice F.vertices) : Mark F Q.layer :=
  ⟨fun {_} => Q.val _,Q.one,Q.value⟩

noncomputable def face : FaceMap A.next F.vertices.next where
  map a := ⟨a.wall,M.val a.src,M.val a.tgt⟩
  joint := by
    intro i a b c k
    cases k with
    | top h => exact .top h _ _ _
    | low p x y z w =>
      dsimp only
      rw [M.mul,M.mul]
      exact .low p _ _ _ _

variable {F : Family S (n+1)} (M : Mark F A)

noncomputable abbrev inside := F.next.pull M.face
abbrev SetAt (a : B) := (F.nerve a).obj (theta (n+1)).pt

noncomputable abbrev Ends (p q : A.X a) : A.Ends := ⟨a,p,q⟩

variable (G : Grids M.inside)
    {x : (theta n).Obj} {X : Shape (theta n)}

def Section (p q : A.X a) (t : (homs (C := theta n) (F.nerve a)).obj x) : Prop :=
  ∃ z : (M.inside.nerve (Ends p q)).obj x, G.has z ∧ z.val = t

structure View (a) (t : (F.nerve a).obj X) where
  node : ∀ i, i ≤ X.len → A.X a
  vertex : ∀ i hi, (F.nerve a).res (Strings.vertex X i hi) t = M.val (node i hi)
  slot : ∀ j, M.Section G (node j.val (Nat.le_of_lt j.isLt)) (node (j.val+1) j.isLt)
    (x := X.slot j) ((F.nerve a).res (column X j) t)

theorem View.ext {a} {t : (F.nerve a).obj X} (p q : M.View G a t) : p = q := by
  have h : p.node = q.node :=
    funext fun i => funext fun hi => M.one a ((p.vertex i hi).symm.trans (q.vertex i hi))
  cases p; cases q
  cases h
  rfl

end Mark
end Family
end WeakUnits.Cells
