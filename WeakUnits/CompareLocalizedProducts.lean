module
public import WeakUnits.LocalizedProducts

@[expose] public section

/-! # Cancelling a faithful comparison in a homotopy square of mapping spaces -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
universe u v w
variable {A B : Relative.{1,0}} {K : Space.{u} 0} {L : Space.{v} 0} {S : Space.{w} 0}
    {x y t : A.Obj} {h : Ids A} {j : Ids B} {F : RelFun A B}
    {m : Hom (prod K L) S} {a : Hom K (maps h x y)} {b : Hom L (maps h y t)} {c : Hom S (maps h x t)}

universe u₁ v₁ w₁
variable {U : Space.{u₁} 0} {V : Space.{v₁} 0} {W : Space.{w₁} 0}
    {n : Hom (prod U V) W} {p : Hom U (maps h x y)} {q : Hom V (maps h y t)} {r : Hom W (maps h x t)}

theorem Square.cancel (v : Square h x y t m a b c) (s : Square h x y t n p q r)
    (f : Hom K U) (g : Hom L V) (i : Hom S W)
    (l : Homotopic a (f.comp p)) (k : Homotopic b (g.comp q))
    (z : Homotopic c (i.comp r)) (d : Invertible r) :
    Homotopic (m.comp i) ((prodMap f g).comp n) := by
  apply d.reflect
  have t₁ := v.change (l.pre (Triangle.fst _ _)) (k.pre (Triangle.snd _ _)) (z.pre m)
  exact t₁.trans (s.pre (prodMap f g)).symm

theorem Square.through (s : Square h x y t n p q r)
    (f : Hom K U) (g : Hom L V) (i : Hom S W)
    (w : Homotopic (m.comp i) ((prodMap f g).comp n)) :
    Square h x y t m (f.comp p) (g.comp q) (i.comp r) :=
  Triangle.through f g i w s

theorem Square.compare (s : Square h x y t m a b c)
    {p : Hom K (maps h x y)} {q : Hom L (maps h y t)} {r : Hom S (maps h x t)}
    (v : Homotopic a p) (w : Homotopic b q) (z : Homotopic c r) :
    Square h x y t m p q r :=
  s.change (v.pre (Triangle.fst _ _)) (w.pre (Triangle.snd _ _)) (z.pre m)

end
end WeakUnits.Rezk.Kan.MG
