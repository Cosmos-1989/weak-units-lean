module
public import Geometry.RealizedStringSquare
public import WeakUnits.TableDichotomy
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section

/-! # Geometric realization of the typed substitution on every string -/

noncomputable section
namespace WeakUnits.Cells.Plane
namespace Tiling
section
open PathCode Ribbon Panel Paths
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
namespace Wires

open Geometry CategoryTheory
open scoped Simplicial

section
variable {L M : (paths E).Ends → Type} {x : Tile L} {y : Tile M}

/-- The partial order has precisely the prescribed labelled refinement relation. -/
private abbrev refinement (x : Tile L) : PartialOrder (StringOf x) where
  le := ColumnRefines
  le_refl := (strings_order (widths E) x).1
  le_trans := (strings_order (widths E) x).2.1
  le_antisymm := (strings_order (widths E) x).2.2

attribute [local instance] refinement

/-- Read all objects and face arrows from the string of refinements. -/
private def unpack (x : Tile L) : Geometry.diagram (stringNerve x) ⟶
    CategoryTheory.nerve (StringOf x) where
  app _ := ↾fun p =>
    { obj := fun i => p.obj i.val (Nat.le_of_lt_succ i.isLt)
      map := fun {_ j} f => homOfLE (p.hom _ _ (leOfHom f) (Nat.le_of_lt_succ j.isLt)).down }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- Convert a Mathlib simplex to its family of labelled refinements. -/
private def pack (x : Tile L) : CategoryTheory.nerve (StringOf x) ⟶
    Geometry.diagram (stringNerve x) where
  app _ := ↾fun p =>
    { obj := fun i h => p.obj ⟨i,Nat.lt_succ_of_le h⟩
      hom := fun i j a h => ⟨leOfHom (p.map (homOfLE
        (show (⟨i,Nat.lt_succ_of_le (a.trans h)⟩ : Fin (_+1)) ≤ ⟨j,Nat.lt_succ_of_le h⟩ from a)))⟩
      unit := fun _ _ => rfl
      comp := fun _ _ _ _ _ _ => rfl }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    rfl

private theorem realize_steps {n : ℕ} {u : StringOf x → StringOf y} {c : StringOf y}
    (s : Steps x y n u (fun _ => c)) (F : StringOf x ⥤ StringOf y) (h : F.obj = u) :
    (SSet.toTop.map (CategoryTheory.nerveMap F)).hom.Nullhomotopic := by
  let a : Geometry.diagram (stringNerve x) ⟶ Geometry.diagram (stringNerve y) :=
    Geometry.arrow (Bar.induced (stringMap s.ordered.1))
  have eq : pack x ≫ a ≫ unpack y = CategoryTheory.nerveMap F := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    exact CategoryTheory.Functor.ext (fun i => congrFun h.symm (p.obj i))
      (fun _ _ _ => Subsingleton.elim _ _)
  rw [← eq, CategoryTheory.Functor.map_comp, SSet.toTop.map_comp a (unpack y)]
  exact ((IntervalWords.interval_contraction s).comp_left
    (SSet.toTop.map (pack x)).hom).comp_right (SSet.toTop.map (unpack y)).hom
end

open CategoryTheory

/-- A single occurrence naming and substitution work on both string orders.
The two maps are induced by taking the rowwise substitution directly and by
first separating occurrences in the original string. -/
theorem padding_space (x : Tile G) (h : Seamless x) (d : 2 ≤ number (widths E) x) :
    ∃ (K : (paths E).Ends → Type) (t : ∀ w, K w → G w) (y : Tile K)
      (R : Amount K) (f : Subst K (Adjoin K)),
      Names (widths E) x y t ∧ optimal y R ∧ Insertions R f ∧
      Simple (f.act y) ∧ Seamless (f.act y) ∧
      number (widths E) (f.act y) = number (widths E) y ∧
      (∀ n, minimum (widths E) (f.act y) n ↔ minimum (widths E) y n) ∧
      (∀ q, Subword q (f.act y) → q ≠ f.act y → decrease (widths E) y q) ∧
      ∃ (A : PartialOrder (StringOf x)) (B : PartialOrder (StringOf y))
        (D : PartialOrder (StringOf (f.act y))),
        A.le = ColumnRefines ∧ B.le = ColumnRefines ∧ D.le = ColumnRefines ∧
        ∃ (i : StringOf x ≃o StringOf y) (m : StringOf y →o StringOf (f.act y))
          (e : (Subst.rename t).act y = x),
          (∀ b, i.symm b = Along e (replace (Subst.rename t) b)) ∧
          (∀ b, m b = replace f b) ∧
          (∃ c : StringOf (f.act y),
            Steps y (f.act y) ((Weight.all K).count y + 1) m (fun _ => c) ∧
            Steps x (f.act y) ((Weight.all G).count x + 1) (fun a => m (i a)) (fun _ => c)) ∧
          let namedMap := (SSet.toTop.map (CategoryTheory.nerveMap m.toFunctor)).hom
          let originalMap := (SSet.toTop.map
            (CategoryTheory.nerveMap (i.toOrderHom.toFunctor ⋙ m.toFunctor))).hom
          namedMap.Nullhomotopic ∧ originalMap.Nullhomotopic ∧
          ∀ z : SSet.toTop.obj (CategoryTheory.nerve (StringOf x)),
            ∀ l : FundamentalGroup (SSet.toTop.obj (CategoryTheory.nerve (StringOf x))) z,
              FundamentalGroup.map originalMap z l = 1 := by
  obtain ⟨K,t,y,j,R,f,N,H,P,I,C,_⟩ := Wires.lemma_10_3 x h d
  obtain ⟨e,a,b⟩ := H.2
  obtain ⟨simple,seamless,count,cost,factors,c',s'⟩ := C
  let _ := refinement x
  let _ := refinement y
  let _ := refinement (f.act y)
  let i : StringOf x ≃o StringOf y :=
    { toFun := j
      invFun := fun v => Along e (replace (Subst.rename t) v)
      left_inv := a
      right_inv := b
      map_rel_iff' := by
        intro u v
        refine ⟨fun h => ?_,fun h => H.1 h⟩
        have k : ColumnRefines (Along e (replace (Subst.rename t) (j u)))
            (Along e (replace (Subst.rename t) (j v))) := changeOrdered e h
        rw [a,a] at k
        exact k }
  let m : StringOf y →o StringOf (f.act y) := ⟨replace f,fun _ _ u => s'.ordered.1 u⟩
  have s : Steps x (f.act y) ((Weight.all G).count x + 1) (fun a => m (i a)) (fun _ => c') := by
    rw [← N.2.2.1]
    exact s'.pre H.1
  have w := realize_steps s (i.toOrderHom.toFunctor ⋙ m.toFunctor) rfl
  exact ⟨K,t,y,R,f,N,P,I,simple,seamless,count,cost,factors,
    refinement x,refinement y,refinement (f.act y),
    rfl,rfl,rfl,i,m,e,fun _ => rfl,fun _ => rfl,⟨c',s',s⟩,
    realize_steps s' m.toFunctor rfl,
    w,fun _ l => Geometry.Loops.null w l⟩

end Wires
end
end Tiling
end WeakUnits.Cells.Plane
end
