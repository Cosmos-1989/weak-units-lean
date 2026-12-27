module
public import Geometry.HornFaces

@[expose] public section

/-! # Adjoining a final vertex to each finite ordinal -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}
open SimplexCategory

namespace Last
variable {a b c : SimplexCategory}

def extend (f : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ := mkHom {
  toFun := fun j => if h : j.val < a.len + 1 then
      (f.toOrderHom ⟨j.val,h⟩).castSucc else Fin.last _
  monotone' := by
    intro i j h
    dsimp
    split
    · split
      · exact Fin.castSucc_le_castSucc_iff.mpr (f.toOrderHom.monotone h)
      exact Fin.le_last _
    split
    · omega
    exact le_rfl }

@[simp] theorem old (f : a ⟶ b) (j : Fin (a.len+1)) :
    (extend f).toOrderHom j.castSucc = (f.toOrderHom j).castSucc := by
  change (if h : j.val < a.len + 1 then (f.toOrderHom ⟨j.val,h⟩).castSucc
    else Fin.last _) = _
  rw [dite_eq_left j.isLt]

@[simp] theorem new (f : a ⟶ b) :
    (extend f).toOrderHom (Fin.last (a.len+1)) = Fin.last _ := by
  change (if h : a.len + 1 < a.len + 1 then
    (f.toOrderHom ⟨a.len+1,h⟩).castSucc else Fin.last _) = _
  rw [dite_eq_right (Nat.lt_irrefl _)]

def add : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len+1⦌
  map := extend
  map_id a := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change (extend (𝟙 a)).toOrderHom j = j
    cases j using Fin.lastCases
    · exact new _
    exact old _ _
  map_comp f g := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change (extend (f ≫ g)).toOrderHom j =
      (extend g).toOrderHom ((extend f).toOrderHom j)
    cases j using Fin.lastCases
    · rw [new,new,new]
    rw [old,old,old]
    rfl

theorem add_δ (j : Fin (n+2)) : add.map (δ j) = δ j.castSucc := by
  change extend (δ j) = δ j.castSucc
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  change (extend (δ j)).toOrderHom l = j.castSucc.succAbove l
  cases l using Fin.lastCases
  · erw [new (δ j),Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _)]
    rfl
  erw [old (δ j),Fin.castSucc_succAbove_castSucc]
  rfl

def base : 𝟭 SimplexCategory ⟶ add where
  app a := δ (Fin.last (a.len+1))
  naturality a b f := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change (Fin.last (b.len+1)).succAbove (f.toOrderHom j) =
      (extend f).toOrderHom ((Fin.last (a.len+1)).succAbove j)
    rw [Fin.succAbove_last,Fin.succAbove_last,old]

end Last

abbrev decal (X : SSet.{u}) : SSet.{u} := Last.add.op ⋙ X

def forget (X : SSet.{u}) : decal X ⟶ X where
  app a := X.map (Last.base.app a.unop).op
  naturality a b f := by
    change X.map (Last.add.map f.unop).op ≫ X.map (Last.base.app b.unop).op = _
    rw [← X.map_comp, ← X.map_comp]
    exact congrArg X.map (congrArg Quiver.Hom.op (Last.base.naturality f.unop).symm)

theorem forget_app (x : X _⦋n+1⦌) :
    (forget X).app (op ⦋n⦌) x = X.δ (Fin.last (n+1)) x := rfl

theorem decal_face (i : Fin (n+2)) (x : X _⦋n+2⦌) :
    (decal X).δ i x = X.δ i.castSucc x := by
  change X.map (Last.add.map (δ i)).op x = _
  rw [Last.add_δ]
  rfl

end
end WeakUnits.Geometry.Joyal
