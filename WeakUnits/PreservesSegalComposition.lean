module
public import WeakUnits.ComposedFamilies

@[expose] public section

/-! # Transporting the composition square through a comparison of complete Segal spaces -/

namespace WeakUnits.Rezk.Kan.MG.Triangle
open Tamsamani Transfer
noncomputable section
universe u v w z
variable {X Y : Space.{1} 1} {x y t : Object X} {x' y' t' : Object Y}
  {K : Space.{u} 0} {L : Space.{v} 0}

variable {S : Space.{w} 0} {m : Hom (prod K L) S}
    {a : Hom K (fixedHom X x y)} {b : Hom L (fixedHom X y t)} {c : Hom S (fixedHom X x t)}
    {a' : Hom K (fixedHom Y x' y')} {b' : Hom L (fixedHom Y y' t')} {c' : Hom S (fixedHom Y x' t')}

def fst (K : Space.{u} 0) (L : Space.{v} 0) : Hom (prod K L) K := ⟨Prod.fst,fun _ _ _ => rfl⟩
def snd (K : Space.{u} 0) (L : Space.{v} 0) : Hom (prod K L) L := ⟨Prod.snd,fun _ _ _ => rfl⟩

abbrev Preserves (d : CSS.Complete X) (m : Hom (prod K L) S)
    (a : Hom K (fixedHom X x y)) (b : Hom L (fixedHom X y t))
    (c : Hom S (fixedHom X x t)) :=
  Composes d ((fst K L).comp a) ((snd K L).comp b) (m.comp c)

theorem descend (d : CSS.Complete X) {e : CSS.Complete Y} (g : Hom X Y)
    (l : g.app x = x') (q : g.app y = y') (r : g.app t = t')
    (v : Invertible (matched g l r))
    (j : Homotopic (a.comp (matched g l q)) a')
    (k : Homotopic (b.comp (matched g q r)) b')
    (s : Homotopic (c.comp (matched g l r)) c')
    (h : Preserves e m a' b' c') : Preserves d m a b c :=
  reflects d g l q r v (h.change (j.symm.pre (fst _ _)) (k.symm.pre (snd _ _)) (s.symm.pre m))

universe u₁ v₁ w₁
variable {U : Space.{u₁} 0} {V : Space.{v₁} 0} {W : Space.{w₁} 0} {p : Hom U (fixedHom X x y)}
    {q : Hom V (fixedHom X y t)} {r : Hom W (fixedHom X x t)}

theorem through {d : CSS.Complete X} {n : Hom (prod U V) W}
    (f : Hom K U) (g : Hom L V) (i : Hom S W)
    (h : Homotopic (m.comp i) ((prodMap f g).comp n))
    (s : Preserves d n p q r) :
    Preserves d m (f.comp p) (g.comp q) (i.comp r) :=
  (h.post r).trans (s.pre (prodMap f g))

end
end WeakUnits.Rezk.Kan.MG.Triangle
