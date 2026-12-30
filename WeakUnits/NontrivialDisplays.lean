module
public import WeakUnits.RootIncidence

@[expose] public section

/-! # Connected fibres over all nongenerators -/
namespace WeakUnits.Cells.Native.RootGraph
open Obstruction
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S} {G : B → Type}

/-- A punctured presentation exists exactly over nongenerators, and then
*any* chosen presentation is a centre for finite zigzags in the fibre. -/
theorem presentations (D : Display (free S G)) {a} (x : (free S G).X a) :
    (¬ ∃ g : G a, includeGen S g = x) ↔
      Nonempty (D.Over ⟨a,x⟩) ∧ ∀ p : D.Over ⟨a,x⟩, Connected D.edge p := by
  rw [admits]
  constructor
  · rintro ⟨v,e⟩
    have l := (D.value v).trans e
    let t : D.Over ⟨a,x⟩ := ⟨_,l⟩
    have d : Connected D.edge t := by
      intro p
      obtain ⟨w,⟨f⟩⟩ := D.cut p.val
      have k := (D.active f).trans p.property
      obtain ⟨r⟩ := (detects v w).mp (e.trans (k.symm.trans (D.value w)))
      obtain ⟨q⟩ := D.follow l k r
      exact ⟨.next q f⟩
    refine ⟨⟨t⟩,fun p q => ?_⟩
    obtain ⟨r⟩ := d p
    obtain ⟨s⟩ := d q
    exact ⟨backtrack (backtrack s .start) (backtrack r .start)⟩
  rintro ⟨⟨p⟩,_⟩
  obtain ⟨w,⟨f⟩⟩ := D.cut p.val
  exact ⟨w,(D.value w).symm.trans ((D.active f).trans p.property)⟩

end WeakUnits.Cells.Native.RootGraph
