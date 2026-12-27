module
public import Geometry.HomotopyComparison
public import Geometry.HornTransfer
public import WeakUnits.SegalInnerHorns

@[expose] public section

/-! # Horizontal inner horns with arbitrary simplicial parameter spaces -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Underlying
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)
open Large (encode decode)
open Rezk.Kan.CSS (row)
open MG.Inner (horn)
variable {i : Fin (n+1)} {K L : SSet.{1}} {A B : Diagram.{1}}

abbrev parameter (A : Diagram.{1}) (K : SSet.{1}) : SSet.{1} :=
  A ⋙ coyoneda.obj (op K)

theorem in_horn (x : (Δ[n] : SSet.{1}) _⦋k⦌) (l : ℕ) :
    x ∈ Λ[n,i].obj (op ⦋k⦌) ↔ (horn i).has (p := (k,())) (k := l) (decode x) := by
  rw [Large.in_horn]
  exact ⟨fun ⟨j,c,h⟩ => ⟨j,c,fun b w => h b (Fin.ext w)⟩,
    fun ⟨j,c,h⟩ => ⟨j,c,fun b w => h b (congrArg Fin.val w)⟩⟩

abbrev external (U : Space.{0} 1) (K : SSet.{1}) :=
  Rezk.Kan.prod U (vert 1 (Large.large K))

def readHorn (f : (Λ[n,i] : SSet) ⟶ parameter (write X) K) :
    Tamsamani.Hom (external (horn i).obj K) X where
  app {p k} t :=
    (f.app (op ⦋p.1⦌) ⟨encode t.1.val,(in_horn _ k).mpr t.1.property⟩).app (op ⦋k⦌) t.2
  nat {p q k l} a s t := by
    let z : (Λ[n,i] : SSet.{1}) _⦋q.1⦌ := ⟨encode t.1.val,(in_horn _ l).mpr t.1.property⟩
    let u : K ⟶ (write X).obj (op ⦋q.1⦌) := f.app _ z
    have e := ConcreteCategory.congr_hom (f.naturality (simplex a.1).op) z
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋k⦌))
      (K.map (simplex s).op t.2)
    refine eq.trans ?_
    have c := ConcreteCategory.congr_hom (u.naturality (simplex s).op) t.2
    exact (congrArg ((write X).map (simplex a.1).op |>.app (op ⦋k⦌)) c).trans
      (X.comp a (Op.ident q) (Delta.ident k) s (u.app (op ⦋l⦌) t.2))

def writeSimplex (w : Tamsamani.Hom (external (row n) K) X) :
    Δ[n] ⟶ parameter (write X) K where
  app p := ↾fun x => {
    app k := ↾fun t => w.app (p := (p.unop.len,())) (k := k.unop.len) (decode x,t)
    naturality k l s := by
      apply ConcreteCategory.hom_ext
      intro t
      have h := w.nat (Op.ident (MG.key p.unop.len)) (delta s.unop) (decode x,t)
      change w.app (p := (p.unop.len,())) (k := l.unop.len)
        (decode x,K.map (simplex (delta s.unop)).op t) = _ at h
      rw [Large.simplex_delta] at h
      exact h }
  naturality p q a := by
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro t
    have h := w.nat (p := (q.unop.len,())) (q := (p.unop.len,()))
      (delta a.unop,()) (Delta.ident k.unop.len) (decode x,t)
    change w.app (p := (q.unop.len,())) (k := k.unop.len)
      ((delta a.unop).comp (decode x),K.map (𝟙 k) t) = _ at h
    rw [K.map_id] at h
    exact h


theorem parameter_quasi (d : CSS.Complete X) (K : SSet.{1}) :
    (parameter (write X) K).Quasicategory := by
  constructor
  intro n i f h₀ hₙ
  have e := MG.Inner.horn_exact (i := i) d h₀ hₙ
  obtain ⟨w,s⟩ := MG.Inner.family e (readHorn f)
  refine ⟨writeSimplex w,?_⟩
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro t
  have q := app_eq (n := 1) s (p := (j.unop.len,())) (k := k.unop.len)
    (⟨decode x.val,(in_horn _ k.unop.len).mp x.property⟩,t)
  have a := congrArg (f.app j) (show (⟨encode (decode x.val),(in_horn _ k.unop.len).mpr
    ((in_horn _ k.unop.len).mp x.property)⟩ : (Λ[n+2,i] : SSet.{1}).obj j) = x from
      Subtype.ext (Large.encode_decode x.val))
  exact (q.trans (ConcreteCategory.congr_hom (NatTrans.congr_app a k) t)).symm

end Underlying
end
end WeakUnits.Geometry.Bisimplicial
