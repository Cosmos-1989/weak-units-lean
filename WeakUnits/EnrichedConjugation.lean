module
public import WeakUnits.EnrichedTruncation

@[expose] public section

/-! # The comparison on arrows between two assembled towers detects weak equivalences -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
open Extraction (onMap revertMap on_revert revert_on)
variable {A B C D : Category n} {M : Model n} {t : (theta n).Obj}
theorem dk_iso {X Y : Model n} (p : Arrow X Y) (q : Arrow Y X)
    (e : p.seq q = Globular.Arrow.id X) (d : q.seq p = Globular.Arrow.id Y) : p.read.DK := by
  apply (Globular.Arrow.criterion p).mp
  have h := congrArg Globular.Arrow.send e
  have k := congrArg Globular.Arrow.send d
  rw [Globular.Arrow.compose,Globular.Arrow.identity] at h k
  intro t
  refine Pasting.HEquiv.of_iso ⟨p.send.val t,q.send.val t,?_,?_⟩
  · intro i v
    exact congrArg (fun g => (Transform.val g t).app (m := i) v) h
  · intro i v
    exact congrArg (fun g => (Transform.val g t).app (m := i) v) k

theorem forward_dk (C : Category n) (x y : C.O) : (forward C x y).read.DK :=
  dk_iso _ _ (forward_back C x y) (back_forward C x y)

theorem back_dk (C : Category n) (x y : C.O) : (back C x y).read.DK :=
  dk_iso _ _ (back_forward C x y) (forward_back C x y)

theorem three {U V W X : Model n} (f : Arrow U V) (g : Arrow V W) (h : Arrow W X)
    (u : f.read.DK) (v : h.read.DK) : (f.seq (g.seq h)).read.DK ↔ g.read.DK := by
  have p := (Globular.Arrow.criterion f).mpr u
  have q := (Globular.Arrow.criterion h).mpr v
  rw [← Globular.Arrow.criterion,← Globular.Arrow.criterion,
    Globular.Arrow.compose,Globular.Arrow.compose]
  exact ⟨fun k t => Pasting.HEquiv.cancel_right (q t) (Pasting.HEquiv.cancel_left (p t) (k t)),
    fun k t => (p t).comp ((k t).comp (q t))⟩

def conjugate (F : Functor A B) : Functor (again A) (again B) :=
  (toInput A).seq (F.seq (fromInput B))

theorem conjugate_dk (F : Functor A B) : (conjugate F).DK ↔ F.DK := by
  have c (x y : A.O) : ((conjugate F).arr x y).read.DK ↔ (F.arr x y).read.DK :=
    three _ _ _ (forward_dk A x y) (back_dk B (F.obj x) (F.obj y))
  constructor
  · rintro ⟨d,k⟩
    refine ⟨?_,fun x y => (c x y).mp (k x y)⟩
    intro y
    obtain ⟨x,p⟩ := d y
    exact ⟨x,(iso_iff (F.obj x) y).mp p⟩
  rintro ⟨d,k⟩
  refine ⟨?_,fun x y => (c x y).mpr (k x y)⟩
  intro y
  obtain ⟨x,p⟩ := d y
  exact ⟨x,(iso_iff (F.obj x) y).mpr p⟩

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
