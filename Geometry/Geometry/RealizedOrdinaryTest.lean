module
public import Geometry.CellwiseClassEquivalence
public import WeakUnits.RealizedEssentialSurjectivity

@[expose] public section

/-! # Definition 7.1 with Mathlib essential surjectivity on realized classes -/
namespace WeakUnits.Geometry.Units.Local
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open Categories (Base weak)
open Sites (simplicial transform pointwise_fibrant)
open Sites.Presented (completeTheta allTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit intoHo exact_marks iso_edge saturated_presheaves)
variable {n : ℕ} {M N : Pre (theta n)}
variable {B : Type} {d w : ℕ} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
open Coherent (H)
open Coherent.Classes (category induced product identity)
open ComponentsOfSpace (labels homeomorphism)
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {f : FaceMap S T} {F : Step f A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V}
    (r : (step h A U).Recursive) (e : (Strict.step (h := h) F p).Marked)
    (s : (step h A' V).Recursive)

abbrev Trunc (a : B) := Categories.Object (category (exists_binary r a) r)

def ordinary (a : B) : Trunc r a ⥤ Trunc s (f.map a) :=
  Categories.functor (induced r e s a)

theorem ess_surj_iff {X Y : Ordinary.Category.{0,0}} (g : Ordinary.Fun X Y) :
    (Categories.functor g).EssSurj ↔ Ordinary.EssentiallySurjective g := by
  constructor
  · intro d y
    obtain ⟨x,⟨b⟩⟩ := d.mem_essImage ⟨y⟩
    exact ⟨x.val,⟨⟨b.inv,b.hom,b.inv_hom_id,b.hom_inv_id⟩⟩⟩
  intro d
  refine ⟨fun y => ?_⟩
  obtain ⟨x,⟨b⟩⟩ := d y.val
  exact ⟨⟨x⟩,⟨(Categories.iso b).symm⟩⟩

theorem isomorphic_iff (i j : A.X a) :
    Nonempty ((⟨i⟩ : Trunc r a) ≅ ⟨j⟩) ↔ equivalent (step h A U) a i j := by
  rw [← Coherent.Classes.iso_iff (exists_binary r a) r]
  exact ⟨fun ⟨b⟩ => ⟨⟨b.hom,b.inv,b.hom_inv_id,b.inv_hom_id⟩⟩,
    fun ⟨b⟩ => ⟨Categories.iso b⟩⟩

theorem definition_7_1_dk :
    (Strict.step (h := h) F p).cellDK ↔
      (∀ a, (ordinary r e s a).EssSurj) ∧
      ∀ a (x y : A.X a), Inverted (homComplete U x y)
        (homComplete V (F.val a x) (F.val a y)) ((Strict.inner e).action (bd x y)) := by
  rw [Coherent.Classes.test r e s]
  exact and_congr (forall_congr' fun b => (ess_surj_iff (induced r e s b)).symm)
    (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      pointwise_inverted _ _ _)

theorem ordinary_equivalence (v : (Strict.step (h := h) F p).cellDK) (a : B) :
    (ordinary r e s a).IsEquivalence :=
  Categories.equivalence (Coherent.Classes.ordinary_equivalence r e s v a)

end
end WeakUnits.Geometry.Units.Local
