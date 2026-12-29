module
public import WeakUnits.PointwiseCartesian
public import WeakUnits.RowFactorization
public import WeakUnits.DiscreteKanFibres

@[expose] public section

/-! # Fibrant replacement that keeps the indexing simplicial set fixed -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Positive.Row (replace replace_mono replace_vertical replace_equiv replace_natural
  fibrantMap fibrantModel replace_fibrant replace_iff)

def Columns (X : Pre delta) := ∀ n, KanObject (X.obj n)

theorem columns_iff (q : Transform X (base S)) :
    Columns X ↔ ∀ n (x : S.obj n), KanObject (stalk q x) :=
  ⟨fun k n x => Over.kan _ (KanObject.to_discrete (k n) (q.val n)) x,
    fun h n => Map.kan_of_fibres (q.val n) (h n)⟩

def cover (q : Transform X (base S)) : Transform (fibrantModel X) (base S) :=
  (base_fibrant S (replace X) (replace_mono X) (replace_vertical X) q).choose

theorem covers (q : Transform X (base S)) : (replace X).thenMap (cover q) = q :=
  (base_fibrant S (replace X) (replace_mono X) (replace_vertical X) q).choose_spec

theorem cover_natural {q : Transform X (base S)} {r : Transform Y (base B)}
    (f : Transform X Y) (u : Map S B) (e : f.thenMap r = q.thenMap (baseMap u)) :
    (fibrantMap f).thenMap (cover r) = (cover q).thenMap (baseMap u) := by
  apply rigid_base
  apply reflect_related (replace_equiv X) (base_fibrant B)
  change Positive.Related (((replace X).thenMap (fibrantMap f)).thenMap (cover r))
    (((replace X).thenMap (cover q)).thenMap (baseMap u))
  rw [replace_natural,covers,← e]
  change Positive.Related (f.thenMap ((replace Y).thenMap (cover r))) _
  rw [covers]
  exact .refl _

theorem cover_injective (q : Transform X (base S)) (k : Columns X) : Injective (cover q) :=
  injective_of_source _ (replace_fibrant k)

theorem cover_at (q : Transform X (base S)) (k : Columns X) (x : S.obj n) :
    HEquiv (atStalk (replace X) (covers q) x) :=
  Over.equiv _ _ (f := (replace X).val n) (g := identity _)
    (fun t => SmallObject.apply_eq (covers q) t) rfl
    (KanObject.to_discrete (k n) (q.val n))
    (KanObject.to_discrete (object_kan (replace_fibrant k) n) ((cover q).val n))
    (discrete_kan _) (discrete_kan _) (replace_equiv _ _) ⟨identity _,.refl _,.refl _⟩

end Total
end
end WeakUnits.Theta.Bisimplex
