module
public import WeakUnits.SelectedPair

@[expose] public section

/-! # Selected two-column diagrams with a general common parameter -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

open Twin (panel bothCols)
variable {R T : (theta n).Obj}
  (s : (M.inside.nerve (Ends x y)).obj R) (u : (M.inside.nerve (Ends y z)).obj R)
  (l : G.has s) (r : G.has u)

def box :
    M.Grid G a (panel R) where
  obj j _ := if j = 0 then x else if j = 1 then y else z
  col := Fin.cases ⟨s,l⟩ (Fin.cases ⟨u,r⟩ (fun j => Fin.elim0 j))

def pairAt : (F.nerve a).obj (panel R) := (M.box G s u l r).label M G

theorem box_mem : (M.select G h).has (M.pairAt G s u l r) :=
  (M.box G s u l r).valid M G h

theorem read₁ :
    (F.nerve a).res (leg R .fst) (M.pairAt G s u l r) = s.val :=
  (F.spine_at a).col ((M.box G s u l r).strip M G) (0 : Fin 2)

theorem read₂ :
    (F.nerve a).res (leg R .snd) (M.pairAt G s u l r) = u.val :=
  (F.spine_at a).col ((M.box G s u l r).strip M G) (1 : Fin 2)

theorem read₃ (hi : i.val = d) :
    (F.nerve a).res (leg R .out) (M.pairAt G s u l r) =
      (M.inside.act (x := R) (.top hi x y z) s u).val :=
  ((Triangle.value (K := F.nerve a) (x := R)
    ⟨_,M.read₁ G s u l r,M.read₂ G s u l r,rfl⟩ (F.spine_at a)).symm).trans
      ((F.graph (x := R) (M.face.joint (.top hi x y z)) s u).2 hi rfl rfl).symm

theorem col_res (g : (theta n).hom T R) (t : (F.nerve a).obj (panel R)) (j : Fin 2) :
    (F.nerve a).res (column (panel T) j) ((F.nerve a).res (bothCols g) t) =
    (F.nerve a).res (up g) ((F.nerve a).res (column (panel R) j) t) :=
  ((F.nerve a).comp _ _ _).trans ((congrArg (fun f => (F.nerve a).res f t)
    (Twin.col_square g j).symm).trans ((F.nerve a).comp _ _ _).symm)

theorem pair_res (g : (theta n).hom T R)
    (v : (M.inside.nerve (Ends x y)).obj T) (w : (M.inside.nerve (Ends y z)).obj T)
    (e : G.has v) (k : G.has w)
    (a₁ : (M.inside.nerve (Ends x y)).res g s = v)
    (a₂ : (M.inside.nerve (Ends y z)).res g u = w) :
    (F.nerve a).res (bothCols g) (M.pairAt G s u l r) = M.pairAt G v w e k := by
  apply strip_one (n := 1) (x := T) (F.spine_at a)
  intro j
  refine (col_res (F := F) g _ j).trans ?_
  change Fin 2 at j
  have b : j = 0 ∨ j = 1 := by omega
  rcases b with rfl|rfl
  · exact (congrArg ((F.nerve a).res (up g)) (M.read₁ G s u l r)).trans
      ((congrArg Subtype.val a₁).trans (M.read₁ G v w e k).symm)
  exact (congrArg ((F.nerve a).res (up g)) (M.read₂ G s u l r)).trans
    ((congrArg Subtype.val a₂).trans (M.read₂ G v w e k).symm)

end Mark
end
end Family
end WeakUnits.Cells
