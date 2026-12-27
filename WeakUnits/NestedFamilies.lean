module
public import WeakUnits.NestedPaths
public import WeakUnits.AlphabetComparison
public import WeakUnits.PartUnion

@[expose] public section

/-! # Comparison on the union with an arbitrary closed family -/

namespace WeakUnits.Cells.Native.Alphabet
open Theta Theta.Site Theta.Collapse Theta.Positive Theta.Positive.PureSite
open Diagram PathRestriction
open Theta.Positive.PureSite.Term (Closed sections)
noncomputable section
variable {n : Nat} {N : System initial.{0} (site n)} {E : Type} (L : Alphabet N E)
    {Z : Pre (siteCat n)} {D F : Word N → Prop}

theorem withLetters (d : Closed D) : Closed (P := pureNerve N) (fun x => L.generated x ∨ D x) :=
  fun _ _ h k => k.imp (Term.AtomicFamily.closed L.atomic h) (d h)

/-- The specified family need not contain the generating letters. The
union is taken in the presheaf, so it also retains every lower section. -/
theorem sections_withLetters (d : Closed D) :
    sections (L.withLetters d) = L.core.union (sections d) := by
  apply Part.ext
  intro a s
  constructor
  · intro h
    by_cases v : PureSite.low n a
    · exact .inl ⟨h.1,fun u => (u v).elim⟩
    exact (h.2 v).imp (fun k => ⟨h.1,fun _ => k⟩) (fun k => ⟨h.1,fun _ => k⟩)
  rintro (h|h)
  · exact ⟨h.1,fun u => .inl (h.2 u)⟩
  exact ⟨h.1,fun u => .inr (h.2 u)⟩

variable (e : Fin 2 → (space (full (pureNerve N)) Z).obj 0)

structure Comparison : Prop where
  whole : Solves (select Z (top L.core)) e
  family : ∀ {D : Word N → Prop} (d : Closed D),
    Solves (select Z (L.core.left (sections d)))
      (fun j => (select Z (top (L.core.union (sections d)))).app (e j))
  between : ∀ {D F : Word N → Prop} (d : Closed D) (f : Closed F)
    (i : Below (L.core.union (sections d)) (L.core.union (sections f))),
    Solves (select Z i) (fun j => (select Z (top (L.core.union (sections f)))).app (e j))
  finish : ∀ {D : Word N → Prop} (d : Closed D),
    Solves (select Z (top (L.core.union (sections d)))) e

theorem comparison (k : InjectiveFibrant Z) (h : ∀ {D : Word N → Prop} (d : Closed D)
    (i : ∀ ⦃x⦄, L.generated x → D x), OverCore Z (L.family d i).initial e) :
    L.Comparison e := by
  have onPart (A : Part (pureNerve N)) (i : Below L.core A) {F : Word N → Prop}
      (f : Closed F) (u : ∀ ⦃x⦄, L.generated x → F x) (v : sections f = A) :
      OverCore Z i e := by
    subst A
    exact h f u
  have all := onPart _ (top L.core) universe_closed (fun _ _ => trivial) Alphabet.whole
  have union {F : Word N → Prop} (f : Closed F) :=
    onPart _ (L.core.left (sections f)) (L.withLetters f) (fun _ i => .inl i)
      (L.sections_withLetters f)
  exact ⟨All.solves all (select_fib k _),fun d => All.solves (union d) (select_fib k _),
    fun d f i => nested k _ i e (union d) (union f),fun d => nested k _ _ e (union d) all⟩

end
end WeakUnits.Cells.Native.Alphabet
