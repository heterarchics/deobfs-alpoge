import Mathlib
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

mutual

inductive ideal_sheaf_relation {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | mk_2 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      ideal_sheaf_relation W p I m Mem Z
  | cubic_growth_dominance {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hm : 2 ≤ m) :
      ideal_sheaf_relation W p I m Mem Z
  | ideal_sheaf_rel {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (M N : W.IdealSheafData) (μ : ℕ)
      (hI : I = M * N)
      (hM : (M.support : Set ↥W) ⊆ Mem)
      (h_mu_bound_2 : m ≤ μ)
      (morphism_evaluation_at_points : (Z.support : Set ↥W) ⊆ ideal_sheaf_vanishing_set N μ)
      (h_analytic_at_8 : ideal_sheaf_relation_aux W p N μ Mem Z) :
      ideal_sheaf_relation W p I m Mem Z
  | localize {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (h_analytic_at_8 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ideal_sheaf_relation (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      ideal_sheaf_relation W p I m Mem Z

inductive ideal_sheaf_relation_aux {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | mk_2 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      ideal_sheaf_relation_aux W p N μ Mem Z
  | cubic_growth_dominance {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h_mu_bound_2 : 2 ≤ μ) :
      ideal_sheaf_relation_aux W p N μ Mem Z
  | ideal_sheaf_relation_aux_intro {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (h_analytic_at_8 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ideal_sheaf_relation_aux (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      ideal_sheaf_relation_aux W p N μ Mem Z
  | find_preimage_divisor {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ideal_sheaf_smooth_over_field ((U z hz).ι ≫ p) (H z hz))
      (nat_le_mul_height : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (h_restricted_prod : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option ((H z hz).subscheme.IdealSheafData))
      (h_j_eq_none : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
        IsOpen ((H z hz).subschemeι.base ⁻¹'
          (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
      (h_ideal_sheaf_7 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
        J z hz = some geometric_sum_divisibility → gen_generic_preservation geometric_sum_divisibility)
      (ideal_sheaf_data_3 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
        J z hz = some geometric_sum_divisibility →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
          ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
            geometric_sum_divisibility.comap V.ι =
              (((N.comap (U z hz).ι).comap (H z hz).subschemeι)).comap V.ι)
      (ideal_sheaf_support : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
        J z hz = some geometric_sum_divisibility →
        ideal_sheaf_relation (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) geometric_sum_divisibility μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
      ideal_sheaf_relation_aux W p N μ Mem Z

end

theorem ideal_sheaf_relation.ideal_sheaf_condition_via_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    ideal_sheaf_relation W p I m Mem Z :=
  ideal_sheaf_relation.mk_2 h

theorem ideal_sheaf_relation.ideal_sheaf_condition_via_multiplicity_bound {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) :
    ideal_sheaf_relation W p I m Mem Z :=
  ideal_sheaf_relation.cubic_growth_dominance hm

theorem ideal_sheaf_relation_aux.ideal_sheaf_condition_via_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    ideal_sheaf_relation_aux W p N μ Mem Z :=
  ideal_sheaf_relation_aux.mk_2 h

theorem ideal_sheaf_relation_aux.ideal_sheaf_condition_via_multiplicity_bound {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h_mu_bound_2 : 2 ≤ μ) :
    ideal_sheaf_relation_aux W p N μ Mem Z :=
  ideal_sheaf_relation_aux.cubic_growth_dominance h_mu_bound_2

end ideal_sheaf_smooth_resolution
