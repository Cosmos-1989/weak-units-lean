module
public import WeakUnits.PreservesSegalComposition

@[expose] public section

/-! # The Segal product on the localization and descent of composition squares -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
universe u v w
variable {A B : Relative.{1,0}} {K : Space.{u} 0} {L : Space.{v} 0} {S : Space.{w} 0}
    {x y t : A.Obj} {h : Ids A} {j : Ids B} {F : RelFun A B}
    {m : Hom (prod K L) S} {a : Hom K (maps h x y)} {b : Hom L (maps h y t)} {c : Hom S (maps h x t)}

def localizedProduct (h : Ids A) (x y t : A.Obj) :
    Hom (prod (maps h x y) (maps h y t)) (maps h x t) :=
  Triangle.compose (CSS.isComplete A) (objectOf h x) (objectOf h y) (objectOf h t)

abbrev Square (h : Ids A) (x y t : A.Obj) (m : Hom (prod K L) S)
    (a : Hom K (maps h x y)) (b : Hom L (maps h y t)) (c : Hom S (maps h x t)) :=
  Triangle.Preserves (CSS.isComplete A) m a b c

theorem product_action (F : RelFun A B) (h : Ids A) (j : Ids B) (x y t : A.Obj) :
    Square j (F.obj x) (F.obj y) (F.obj t) (localizedProduct h x y t)
      (action F h j x y) (action F h j y t) (action F h j x t) :=
  Triangle.action (CSS.induced F) (on_objects F h j x) (on_objects F h j y) (on_objects F h j t)
    (CSS.isComplete A) (CSS.isComplete B)

theorem descend_product (e : Equivalence F)
    {a' : Hom K (maps j (F.obj x) (F.obj y))} {b' : Hom L (maps j (F.obj y) (F.obj t))}
    {c' : Hom S (maps j (F.obj x) (F.obj t))}
    (p : Homotopic (a.comp (action F h j x y)) a')
    (q : Homotopic (b.comp (action F h j y t)) b')
    (r : Homotopic (c.comp (action F h j x t)) c')
    (u : Square j (F.obj x) (F.obj y) (F.obj t) m a' b' c') :
    Square h x y t m a b c :=
  Triangle.descend _ (CSS.induced F) (on_objects F h j x) (on_objects F h j y) (on_objects F h j t)
    (mapping_equivalence h j e x t) p q r u

theorem Square.equation (s : Square h x y t m a b c) :
    Homotopic (m.comp c) ((prodMap a b).comp (localizedProduct h x y t)) := s

end
end WeakUnits.Rezk.Kan.MG
