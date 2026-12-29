module
public import WeakUnits.GeneratorImages

@[expose] public section

/-! # Equality of the two immediate sides of each lowered generator -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {A : Type}

/-- Only one-dimensional drops enter the relation. The common image of
the two sides may have even smaller dimension. -/
def Sides (p : (theta n).hom x y) (F : (theta n).hom g x → A) :=
  ∀ {t} (d : (theta n).hom t g) (l r : (theta n).hom g t)
    (u : (theta n).hom t x) (v : (theta n).hom g y),
    (Support.thetaSystem n).globe t → (Support.thetaSystem n).inert u →
    (Support.thetaSystem n).size t = (Support.thetaSystem n).size g + 1 →
    (theta n).mul l d = (theta n).unit g → (theta n).mul r d = (theta n).unit g →
    (theta n).mul u p = (theta n).mul d v →
    F ((theta n).mul l u) = F ((theta n).mul r u)

theorem sides {p : (theta n).hom x y} {a : X.obj x}
    (h : Respects (yo y) X p a) (g : (theta n).Obj) :
    Sides p (fun i : (theta n).hom g x => X.res i a) := by
  intro t d l r u v ht hu k bl br e
  have c : Lowered (yo y) ((theta n).mul u p) := by
    rw [e]
    exact drop (X := yo y) (d := d) ⟨l,bl⟩ (by omega) v
  obtain ⟨b,j⟩ := collapse_test (h u ht hu c) ht (d := d) ⟨l,bl⟩ k
  dsimp only
  rw [← X.comp,← X.comp,← j,X.comp,X.comp,bl,br]

section
variable {U V : Shape (theta n)} {p : Hom U V} {i : Fin U.len} {j : Fin V.len}

theorem along_slot (hp : Split (C := wreath (theta n)) p)
    (c : Cross p.outer i j)
    {F : Hom (susp g) U → A} (h : Sides (n := n+1) p F) :
    Sides (p.inner i j c) (fun a : (theta n).hom g (U.slot i) => F (edge i a)) := by
  intro t d l r u v ht hu k bl br e
  have m : mul (edge i u) p = mul (up d) (edge j v) := by
    rw [edge_comp hp c u,e, up_edge]
  have q := h (up d) (up l) (up r) (edge i u) (edge j v)
    (edge_globe ht) (edge_inert hu)
    (by rw [suspended_size,suspended_size,k])
    ((up_mul l d).trans ((congrArg up bl).trans (up_unit _)))
    ((up_mul r d).trans ((congrArg up br).trans (up_unit _))) m
  exact (congrArg F (up_edge l i u).symm).trans (q.trans (congrArg F (up_edge r i u)))

theorem adjacent {F : Hom (pt (theta n)) U → A}
    (h : Sides (n := n+1) p F) (c : Joint p.outer i) :
    F (Strings.vertex U i.val (Nat.le_of_lt i.isLt)) =
      F (Strings.vertex U (i.val+1) i.isLt) := by
  obtain ⟨t⟩ := (thetaClosed n).connected (theta n).pt (U.slot i)
  have ht : (Support.thetaSystem n).inert t := by
    cases n with
    | zero => trivial
    | succ n =>
      rw [point_repr t]
      exact vertex_inert _ _ _
  have g : (Support.thetaSystem n).globe (theta n).pt :=
    (disk_class n _).mpr ⟨0,Nat.zero_le _,by cases n <;> rfl⟩
  have sz : (Support.thetaSystem n).size (theta n).pt = 0 := by cases n <;> rfl
  have w := h ((theta (n+1)).last (susp (theta n).pt))
    (source _) (target _) (edge i t) (Strings.vertex V _ (p.outer.bound i.val (Nat.le_of_lt i.isLt)))
    (edge_globe g) (edge_inert ht) (by rw [suspended_size,sz]; rfl)
    (((theta (n+1)).unique _).trans ((theta (n+1)).unique _).symm)
    (((theta (n+1)).unique _).trans ((theta (n+1)).unique _).symm) (constant_edge p i c t)
  exact (congrArg F (edge_left i t).symm).trans (w.trans (congrArg F (edge_right i t)))

end

end Quotients
end
end WeakUnits.Theta.Dimension
