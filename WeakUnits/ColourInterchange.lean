module
public import WeakUnits.ColourRelations

@[expose] public section

/-! # The middle colours in a rectangular interchange have the same split -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {C : Type} {G K L : U.Ends → Type} {D : Widths U}
    {x y z t u v : Tile G} {a b c r s : Tile K} {i₀ i₁ o₀ o₁ h k : List C}

namespace Wiring

variable {P Q R T : Trace C K}

theorem unpack (p : Vt x y u) (q : Vt z t v)
    (l : Fits D x P) (m : Fits D y Q) (r : Fits D z R) (s : Fits D t T)
    (a₀ : Tensor P R i₀ o₀ a) (b₀ : Tensor Q T i₁ o₁ b) (e : o₀ = i₁)
    (j : Vt a b c) : Tensor (Stack P Q) (Stack R T) i₀ o₁ c := by
  obtain ⟨f,g,i⟩ := a₀
  obtain ⟨h,k,u⟩ := b₀
  have w := (l.sizes f).2.trans ((congrArg D.len p.vertical.2.1).trans (m.sizes h).1.symm)
  obtain ⟨rfl,rfl⟩ := List.append_inj e w
  have a := (l.shape f).2.trans (p.vertical.2.1.trans (m.shape h).1.symm)
  have b := (r.shape g).2.trans (q.vertical.2.1.trans (s.shape k).1.symm)
  obtain ⟨_,_,v,w,p⟩ := square_back i u j a b
  exact .mk (.mk f h v) (.mk g k w) p

theorem exchange (p : Vt x y u) (q : Vt z t v)
    (l : Fits D x P) (m : Fits D y Q) (r : Fits D z R) (s : Fits D t T) :
    Tensor (Stack P Q) (Stack R T) = Stack (Tensor P R) (Tensor Q T) := by
  funext i o a
  apply propext
  constructor
  · rintro ⟨⟨f,g,e⟩,⟨h,k,j⟩,u⟩
    obtain ⟨_,_,v,w,p⟩ := square e j u
    exact .mk (.mk f h v) (.mk g k w) p
  rintro ⟨f,g,j⟩
  exact unpack p q l m r s f g rfl j

namespace Gate
open Expression
variable (F : Gate D C G K) {w : U.Ends}

def unit (g : G w) : Trace C K :=
  fun l m a => ∃ k : K w, F.gate g l m k ∧ a = Tile.symbol k

def raw : ∀ {w}, Term U.next G w → Trace C K
  | _,.gen g => F.unit g
  | _,.mul (i := i) _ x y => if i = 0 then Tensor (raw x) (raw y) else Stack (raw x) (raw y)

theorem fits (e : Term U.next G w) : Fits D (pack e) (F.raw e) := by
  induction e with
  | gen g =>
    constructor
    · rintro _ _ _ ⟨_,_,rfl⟩
      exact ⟨rfl,rfl⟩
    rintro _ _ _ ⟨_,h,_⟩
    exact F.legal h
  | mul p x y l r =>
    rcases direction p with rfl|rfl
    · exact Fits.tensor (join p x y) l r
    exact Fits.stack (join p x y) l r

theorem invariant {x y : Term U.next G w} (e : Eqn x y) : F.raw x = F.raw y := by
  induction e with
  | same => rfl
  | sym _ h => exact h.symm
  | seq _ _ h k => exact h.trans k
  | cong _ _ _ h k => simp only [raw,h,k]
  | assoc p =>
    rcases direction p with rfl|rfl
    · exact tensor_assoc
    exact stack_assoc
  | exchange ij p q r _ _ _ x y z w =>
    rcases direction p with rfl|rfl <;> rcases direction r with rfl|rfl
    · contradiction
    · contradiction
    · exact exchange (join p x y) (join q z w) (F.fits x) (F.fits y) (F.fits z) (F.fits w)
    · contradiction

end Gate

end Wiring

end
end WeakUnits.Cells.Plane
