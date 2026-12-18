module
public import WeakUnits.IndexBijection

@[expose] public section

/-! # Separating internal edges of blocks and edges between blocks -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Families
open Coordinates (joint)
variable {I J : Type} {E : I → Simp} {F : J → Simp}
noncomputable section

variable {L : I → Type} (G : ∀ i, L i → Simp) (F : J → Simp)

abbrev packed := times (pi (fun i => pi (G i))) (pi F)

def together : (Sigma L ⊕ J) → Simp
  | .inl ij => G ij.1 ij.2
  | .inr j => F j

def regroup : SimpIso (packed G F) (pi (together G F)) where
  to :=
    { app t u := match u with
        | .inl ij => t.1 ij.1 ij.2
        | .inr j => t.2 j
      natural _ _ := by funext u; cases u <;> rfl }
  inv := ⟨fun t => (fun i j => t (.inl ⟨i,j⟩),fun j => t (.inr j)),fun _ _ => rfl⟩
  left _ := rfl
  right _ := by funext u; cases u <;> rfl

variable {G F}
theorem separate {D : Type} {H : D → Simp} (u : (Sigma L ⊕ J) → D)
    {f : Map K (pi H)} {g : Map K (pi (fun i => pi (G i)))} {r : Map K (pi F)}
    (a : Function.Injective u) (b : Function.Surjective u)
    (s : ∀ i j, same (f.thenMap (atCoord H (u (.inl ⟨i,j⟩))))
      ((g.thenMap (atCoord _ i)).thenMap (atCoord (G i) j)))
    (t : ∀ j, same (f.thenMap (atCoord H (u (.inr j)))) (r.thenMap (atCoord F j)))
    (k : TrivialFibration f) : TrivialFibration (joint g r) := by
  intro Z U V l
  have c : TrivialFibration ((joint g r).thenMap (regroup G F).to) :=
    reorder u (f := f) a b (by rintro (⟨i,j⟩|j); exact s i j; exact t j) k
  exact TrivialFibration.cancel c (regroup G F).one l

end
end Families
end WeakUnits.Pasting
