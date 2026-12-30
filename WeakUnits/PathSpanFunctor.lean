module
public import WeakUnits.PathSpanMap

@[expose] public section

/-! # A functorial common source for two natural transformations into the same model -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site SmallObject
open Pasting
open Direct.LabelPath (paths endAt)
noncomputable section
variable {C : Cat} {X Y Z T D : Pre C} {f : Transform X Z} {g : Transform Y Z}
variable {X' Y' Z' X'' Y'' Z'' : Pre C}
    {f' : Transform X' Z'} {g' : Transform Y' Z'}
    {f'' : Transform X'' Z''} {g'' : Transform Y'' Z''}

theorem composition (x : Transform X X') (y : Transform Y Y') (z : Transform Z Z')
    (x' : Transform X' X'') (y' : Transform Y' Y'') (z' : Transform Z' Z'')
    (e : f.thenMap z = x.thenMap f') (d : g.thenMap z = y.thenMap g')
    (e' : f'.thenMap z' = x'.thenMap f'') (d' : g'.thenMap z' = y'.thenMap g'')
    (p : f.thenMap (z.thenMap z') = (x.thenMap x').thenMap f'')
    (q : g.thenMap (z.thenMap z') = (y.thenMap y').thenMap g'') :
    mapSpan _ _ _ p q = (mapSpan x y z e d).thenMap (mapSpan x' y' z' e' d') :=
  ext rfl rfl rfl

variable {M : Pre C → Prop} (P : Theory M)
open Rect.Direct (category)

include P in
theorem weak_iff {A B : (category M).Obj} (f : (category M).Hom A B) :
    (category M).weak f ↔ ∀ t, HEquiv (f.val t) := by
  have a : InjectiveFibrant A.val := P.fibrant A.property
  have b : InjectiveFibrant B.val := P.fibrant B.property
  exact forall_congr' fun t => weakMap_detect
    ((cylinder_iff _).mpr (Site.object_kan a t))
    ((cylinder_iff _).mpr (Site.object_kan b t))

end
end WeakUnits.Theta.Positive.CommonSpan
