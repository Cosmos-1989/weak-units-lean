module
public import WeakUnits.FunctorialMaps

@[expose] public section

/-! # Definition 7.1 including essential surjectivity and the realized hom comparisons -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

variable {C : Type} {T : Signature C d w} {f : FaceMap S T} {A' : Layer T}
    {V : Tower w A'.next n} {X : Tower w S n} {Y : Tower w T n}

theorem composition_iff (r : Functorial U) :
    Binary h U a ↔ ∀ x y z : A.X a, Preserves (comp h U x y z) := by
  have k := (functorial_iff U).mp r
  have l (x y z : A.X a) :=
    morphism ((functorial_iff _).mpr (recursive (homs x y) (homs y z) k k)) r (comp h U x y z)
  exact ⟨fun D x y z => (l x y z).mpr (D.out x y z),
    fun m => realized k ((closed_iff k).mpr fun x y z => (l x y z).mp (m x y z))⟩

theorem definition_7_1 :
    Functorial (step h A U) ↔ Functorial U ∧
      (∀ a (x y z : A.X a), Preserves (comp h U x y z)) ∧
      ∀ a (D : Binary h U a) (x : A.X a), ∃ p : Cells.Hom U.layer x x, WeakUnit D p := by
  constructor
  · intro e
    have r := (functorial_iff _).mp e
    have s := (functorial_iff _).mpr r.tail
    exact ⟨s,fun a => (composition_iff s).mp (exists_binary r a),
      fun _ D x => all_weak r D x⟩
  rintro ⟨g,b,k⟩
  rw [Functorial]
  exact ⟨g,fun a => ⟨(composition_iff g).mpr (b a),k a _⟩⟩

theorem dk_step {p : Step f A A'} {q : Strict p.next U V}
    (r : Functorial (step h A U)) (s : Functorial (step h A' V))
    (e : Preserves (Strict.step (h := h) p q)) :
    (Strict.step (h := h) p q).DK ↔
      (∀ a y, ∃ x, equivalent (step h A' V) (f.map a) (p.val a x) y) ∧
      ∀ a (x y : A.X a),
        Pointwise (Strict.Marked.action (Strict.inner ((morphism r s _).mp e)) (bd x y)) := by
  have R := (functorial_iff _).mp r
  have L := (functorial_iff _).mp s
  rw [Strict.DK,related L,← Strict.criterion R.tail L.tail
    (Strict.inner ((morphism r s _).mp e))]
  exact and_congr Iff.rfl ⟨fun z _ x y => z (bd x y),fun z ⟨a,x,y⟩ => z a x y⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
