module
public import WeakUnits.ProductRealization
public import WeakUnits.StrictProductProperty

@[expose] public section

/-! # Universality in the category of all recursive towers -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

variable {E : Type} {K : Signature E d w} {l : FaceMap K R} {f : FaceMap R S} {g : FaceMap R T}
    {X : Tower w K n} {U : Tower w S n} {V : Tower w T n}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {s : Strict (l.seq f) X U} {t : Strict (l.seq g) X V}

theorem composite {u : Strict l X (product f g U V).obj}
    (a : E) (i : u.seq (product f g U V).fst = s) (j : u.seq (product f g U V).snd = t) :
    (u.onNerve.mor a).seq (label f g U.label V.label (l.map a)) =
      (Strict.pre s U.label a).pair (Strict.pre t V.label a) := by
  subst s t
  apply Mor.ext
  intro z m x
  exact Prod.ext (congrArg (((U.label _).val z).app (m := m))
    (Strict.app_seq u (product f g U V).fst z a x).symm)
    (congrArg (((V.label _).val z).app (m := m))
    (Strict.app_seq u (product f g U V).snd z a x).symm)

theorem zip_marked (c : X.Recursive) (r : U.Recursive) (v : V.Recursive)
    (a : s.Marked) (b : t.Marked) :
    (zip (l := l) (f := f) (g := g) s t).Marked := by
  have e := zip_proj (l := l) (f := f) (g := g) s t
  refine Recognition.marked _
    (fun i => (Strict.Marked.action a i).pair (Strict.Marked.action b i))
    ?_ (original c) (recognize f g r v)
  intro i
  refine Eq.trans ?_ (composite i e.1 e.2).symm
  exact congr (congrArg Mor.pair (Strict.Marked.natural a i)) (Strict.Marked.natural b i)

theorem pairing (c : X.Recursive) (r : U.Recursive) (v : V.Recursive)
    (a : s.preservesCells) (b : t.preservesCells) :
    ∃ u : Strict l X (product f g U V).obj, u.preservesCells ∧
      u.seq (product f g U V).fst = s ∧ u.seq (product f g U V).snd = t ∧
      ∀ z : Strict l X (product f g U V).obj, z.seq (product f g U V).fst = s →
        z.seq (product f g U V).snd = t → z = u := by
  have p := zip_proj (l := l) (f := f) (g := g) s t
  have m := zip_marked (l := l) (f := f) (g := g) c r v
    ((Strict.marked_cells c r s).mpr a) ((Strict.marked_cells c v t).mpr b)
  exact ⟨_,(Strict.marked_cells c (recursive f g r v) _).mp m,p.1,p.2,fun z => unique s t z⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
