module
public import WeakUnits.DisjointLayer

@[expose] public section

/-! # No mixed products appear after passing to parallel boundaries -/
namespace WeakUnits.Cells.Native.Union
open Fibres
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}

def unpack : (Σ b, At f A b) → Σ i, Σ a, (A i).X a
  | ⟨_,.put i a x⟩ => ⟨i,a,x⟩

def node (s : Separated f) (A : ∀ i, Layer (S i)) (i : I) :=
  (put s A i).next

theorem view {V : Layer T} {x y z : V.Ends} {k} (p : V.next.P k x y z) :
    (∃ c, T.P k x.wall y.wall c) ∨
      (k.val = d ∧ (⟨x.wall,x.tgt⟩ : Σ b, V.X b) = ⟨y.wall,y.src⟩) := by
  cases p with
  | low q => exact .inl ⟨_,q⟩
  | top e => exact .inr ⟨e,rfl⟩

theorem nodes (s : Separated f) (A : ∀ i, Layer (S i)) :
    Separated (node s A) := by
  constructor
  · intro i j a b k c p
    rcases view (V := layer s A) p with ⟨_,q⟩ | ⟨_,e⟩
    · exact s.same (a := a.wall) (b := b.wall) q
    · exact congrArg (fun u => (unpack (A := A) (f := f) u).1) e
  · intro i a b k c p
    cases a with | mk a x y =>
      cases b with | mk b z w =>
        rcases view (V := layer s A) p with ⟨_,q⟩ | ⟨r,e⟩
        · obtain ⟨_,l⟩ := s.lift (i := i) (a := a) (b := b) q
          exact ⟨_,Layer.Join.low l x y z w⟩
        · have t : (⟨i,a,y⟩ : Σ j, Σ u, (A j).X u) = ⟨i,b,z⟩ :=
            congrArg (unpack (A := A) (f := f)) e
          have h : (⟨a,y⟩ : Σ u, (A i).X u) = ⟨b,z⟩ := eq_of_heq (Sigma.mk.inj t).2
          cases h
          exact ⟨_,Layer.Join.top r x y w⟩

end
end WeakUnits.Cells.Native.Union
