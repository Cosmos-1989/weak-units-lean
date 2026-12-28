module
public import WeakUnits.TwoCellReduction

@[expose] public section

variable {width : Nat}

/-! # Every word in a representative of the identity acts as the identity -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

variable {n : Nat} {N : System L.next (site n)}
    {D : FamilyOf (n := n+1) (extend j N)}

theorem acts_product (h : d < width) {p q : Cells.Hom L x x}
    (l : Acts L ⟨d,h⟩ rfl (Related D) p) (r : Acts L ⟨d,h⟩ rfl (Related D) q) :
    Acts L ⟨d,h⟩ rfl (Related D) (Cells.times L ⟨d,h⟩ rfl p q) := by
  constructor
  · intro y u
    have s := L.laws.1 (high h x x x) (high h x x y) (high h x x y) (high h x x y) p q u
    exact (congrArg (fun v => Related D (bd x y) v u) s).mpr
      ((l.1 y (Cells.times L ⟨d,h⟩ rfl q u)).trans (r.1 y u))
  intro y u
  have s := L.laws.1 (high h y x x) (high h y x x) (high h x x x) (high h y x x) u p q
  exact (congrArg (fun v => Related D (bd y x) v u) s).mp
    ((r.2 y (Cells.times L ⟨d,h⟩ rfl u p)).trans (l.2 y u))

theorem all_words (h : d < width) (f : Step (selectObj x).next (Words d width) L)
    (g : ∀ b, Acts L ⟨d,h⟩ rfl (Related D) (a := a) (x := x) (f.val b (gen _ b)))
    {b : (vertex d width).Ends} (z : (Words d width).X b) :
    Acts L ⟨d,h⟩ rfl (Related D) (a := a) (x := x) (f.val b z) := by
  induction z using Quotient.inductionOn with
  | _ z =>
    induction z with
    | gen t => exact g _
    | @mul i l r t m q u ih ik =>
      obtain rfl : i = ⟨d,h⟩ := Fin.ext (direction m)
      exact (congrArg (fun v => Acts L ⟨d,h⟩ rfl (Related D) (a := a) (x := x) v)
        (f.mult m (Quotient.mk _ q) (Quotient.mk _ u))).mpr (acts_product h ih ik)

theorem all_word_marks {F : FamilyOf (n := n+2) (extend h (extend j N))}
    {W : System (Words d width).next (site n)}
    {f : Step (selectObj x).next (Words d width) L}
    (m : Map f.next W N)
    (g : ∀ b, Acts L ⟨d,h⟩ rfl (Related (down F)) (a := a) (x := x) (f.val b (gen _ b)))
    (b : Unit) (y : (vertex d width).X b)
    (v : Cells.Hom (atoms (n := n+1) (extend j W)) y y) :
    IsIdentity F a x (((String.extendMap m j).atShape (theta (n+1)).pt).val (bd y y) v) := by
  let p := v.node 0 (Nat.le_refl _)
  have eq : String.point W p = v := String.point_empty v
  rw [← eq]
  have k := String.point_map (a := bd y y) m p
  exact (congrArg (IsIdentity F a x) k).mpr
    ((point_acts (F := F) (R' := Related (down F)) rfl _).mpr (all_words h f g p))

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
