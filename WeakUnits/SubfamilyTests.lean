module
public import WeakUnits.UniversalSourceComparison
public import WeakUnits.NaturalFourTheorem

@[expose] public section

/-! # Testing full-height restrictions on arbitrary stable closed families -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Ordinary Positive Positive.PureSite
open Positive.PureSite.Term (Cell Closed sections AtomicFamily)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.Diagram
open CellLevel Bundle Adjoin
open Site.PathRestriction (Solves)
noncomputable section
variable {n : Nat} {J : Category.{0,0}} {L : CellLevel n} {P : J.Obj → Four.{0}}
    {X : SetPre (siteCat n)} {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)}
    {U : Source J (siteCat n)} {Z : Source J (siteCat 4)}
    {R : Indexed.Target J (siteCat 4)}

structure TestFamily (X : SetPre (siteCat 4)) where
  start : Part X
  admits : Part X → Prop
  first : admits start
  least : ∀ A, admits A → Below start A

def subfamilies {D : Cell X → Prop} (d : AtomicFamily D) (H : Part X → Part Y) :
    TestFamily Y where
  start := H (sections d.closed)
  admits A := ∃ W : Cell X → Prop, ∃ w : Closed W,
    (H (sections d.closed)).union (H (sections w)) = A
  first := ⟨D,d.closed,Part.ext fun _ => ⟨fun h => h.elim id id, Or.inl⟩⟩
  least := by
    rintro _ ⟨_,w,rfl⟩
    exact Part.left _ _

variable {T : Pre (siteCat 4)} {e : Fin 2 → (Site.space (full Y) T).obj 0}

structure Tests (A : TestFamily Y) (e : Fin 2 → (Site.space (full Y) T).obj 0) : Prop where
  finish : ∀ {B}, A.admits B → Solves (select T (top B)) e
  between : ∀ {B C}, A.admits B → A.admits C → ∀ i : Below B C,
    Solves (select T i) (fun j => (select T (top C)).app (e j))

theorem tests {D : Cell X → Prop} (d : AtomicFamily D) (F : Domains X V Y T)
    (h : Families (sections d.closed) F e) : Tests (subfamilies d F.part) e := by
  constructor
  · rintro _ ⟨_,w,rfl⟩
    exact h.finish w
  rintro _ _ ⟨_,w,rfl⟩ ⟨_,z,rfl⟩ i
  exact h.between w z i

end
end WeakUnits.Theta.Indexed.Computads
