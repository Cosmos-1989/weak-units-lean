module
public import WeakUnits.AlphabetFiltration

@[expose] public section

/-! # Relative comparison on any factor-closed family of free three-cells -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Theta.Positive.PureSite
open Diagram
namespace Alphabet
open Theta.Positive.PureSite.Term
variable {N : System initial.{0} (site n)} {E : Type} (L : Alphabet N E)

abbrev core := sections (AtomicFamily.closed L.atomic)

theorem universe_closed : PureSite.Term.Closed (P := pureNerve N) (fun _ => True) :=
  fun _ _ _ _ => trivial

theorem whole : sections (universe_closed (N := N)) = full (pureNerve N) := by
  apply Part.ext
  intro a t
  cases a with
  | none => cases t
  | some a => exact ⟨fun _ => trivial,fun _ => ⟨(fun e => nomatch e),fun _ => trivial⟩⟩

theorem on_core {a} (s : (pureNerve N).obj a) :
    L.core.has s ↔ (skeletonOf (pureNerve N)).has s ∨
      ∃ t : ¬ PureSite.low n a, ∃ i, L.letter i = PureSite.Term.total (P := pureNerve N) t s := by
  constructor
  · intro h
    by_cases k : PureSite.low n a
    · exact .inl ((on_skeleton s).mpr ⟨h.1,k⟩)
    exact .inr ⟨k,h.2 k⟩
  rintro (h|⟨k,e⟩)
  · exact ⟨h.1,fun t => (h.2 t).elim⟩
  exact ⟨PureSite.Term.real k,fun _ => e⟩

variable {D : Word N → Prop} (f : PureSite.Term.Closed D) (i : ∀ ⦃x⦄, L.generated x → D x)
  {Y : Pre (siteCat n)} (e : Fin 2 → (space (sections f) Y).obj 0)

theorem relative (k : Target 1 Y) : (L.family f i).Relative e :=
  (L.family f i).connected_presentations e k (L.connected f i)

theorem relative_of_existence (k : Target 2 Y) (t : ∀ w, (L.family f i).ExistsAt e w) :
    (L.family f i).Relative e :=
  (L.family f i).degree_two e k (L.connected f i) t

theorem on_all (k : Target 1 Y) (e : Fin 2 → (space (full (pureNerve N)) Y).obj 0) :
    PathRestriction.All (select Y (top L.core)) e := by
  have b (U : Part (pureNerve N)) (j : U = sections universe_closed)
      (i : Below L.core U) (u : Fin 2 → (space U Y).obj 0) :
      PathRestriction.All (select Y i) u := by
    subst U
    exact L.relative universe_closed (fun _ _ => trivial) u k
  exact b _ whole.symm _ e

end Alphabet

end Native
end
end WeakUnits.Cells
