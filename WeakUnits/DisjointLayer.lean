module
public import WeakUnits.SeparatedWalls

@[expose] public section

/-! # Associativity and interchange in the disjoint family of cells -/
namespace WeakUnits.Cells.Native.Union
open Fibres
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}

theorem laws (s : Separated f) (A : ∀ i, Layer (S i)) :
    Strict (Y := At f A) (P := T.P) (multiply s A) := by
  constructor
  · intro k a b c d e g ab dc bc ae x y z
    cases x
    rename_i i r x
    cases y
    rename_i j t y
    cases z
    rename_i l u z
    have e₁ : i = j := s.same ab
    have e₂ : j = l := s.same bc
    subst l j
    obtain ⟨v,p⟩ := s.lift ab
    obtain ⟨w,q⟩ := s.lift bc
    obtain ⟨b,r₁,r₂⟩ := (S i).triple p q
    have hd := T.unique ab ((f i).joint p)
    have he := T.unique bc ((f i).joint q)
    subst d e
    have hg := T.unique dc ((f i).joint r₁)
    subst g
    dsimp only
    erw [multiply_put (A := A) s p, multiply_put (A := A) s q, multiply_put (A := A) s r₁, multiply_put (A := A) s r₂]
    exact congrArg (At.put i b) ((A i).laws.1 p r₁ q r₂ x y z)
  · intro k l a b c d e f' g h t kl ab cd ef ac bd gh x y z w
    cases x
    rename_i i a x
    cases y
    rename_i j b y
    cases z
    rename_i r c z
    cases w
    rename_i u d w
    have e₁ : i = j := s.same ab
    have e₂ : i = r := s.same ac
    have e₃ : r = u := s.same cd
    subst u r j
    obtain ⟨_,p⟩ := s.lift ab
    obtain ⟨_,q⟩ := s.lift cd
    obtain ⟨_,m⟩ := s.lift ac
    obtain ⟨_,n⟩ := s.lift bd
    obtain ⟨b,r₁,r₂⟩ := (S i).rect kl p q m n
    have he := T.unique ab ((f i).joint p)
    have hf := T.unique cd ((f i).joint q)
    have hg := T.unique ac ((f i).joint m)
    have hh := T.unique bd ((f i).joint n)
    subst e f' g h
    have ht := T.unique ef ((f i).joint r₁)
    subst t
    dsimp only
    erw [multiply_put (A := A) s p, multiply_put (A := A) s q, multiply_put (A := A) s m, multiply_put (A := A) s n,
      multiply_put (A := A) s r₁, multiply_put (A := A) s r₂]
    exact congrArg (At.put i b) ((A i).laws.2 kl p q r₁ m n r₂ x y z w)

def layer (s : Separated f) (A : ∀ i, Layer (S i)) : Layer T :=
  ⟨At f A, multiply s A, laws s A⟩

def put (s : Separated f) (A : ∀ i, Layer (S i)) (i : I) :
    Step (f i) (A i) (layer s A) :=
  ⟨At.put i, fun p x y => (multiply_put (A := A) s p x y).symm⟩

end
end WeakUnits.Cells.Native.Union
