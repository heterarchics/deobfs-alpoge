module
public import Proofs.partial_fraction_lift
public import Proofs.witt_filtration_poly
public import Proofs.aeval_ratio_section
public import Proofs.valuation_threshold_function
import Proofs.transcendental_separable_extensions
import Proofs.residue_valuation_power

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendence_cone_data k K]

theorem trace_residue_decomposition {t : K} (ht : transcendental_separable_field_extension_valuation k t) :
    ∃ res : k → k⟮t⟯ →ₗ[k] k, (∀ a, tree_data_witt_verschiebung_filtration_2.residue_map_transcendental k (res a) (AdjoinSimple.gen k t) {a}) ∧
      ∀ (a : k) (g : K), eval_finite_support_sum k t (valuation_indicator_function_linear_recurrence_and_polynomial_bounds t a g) = res a (Algebra.trace k⟮t⟯ K g) := by
  classical
  let := transcendental_restrict_scalars_finite_dim (k := k) ht
  have hg := adjoin_simple_gen_transcendental_separable (k := k) ht
  set ξ := AdjoinSimple.gen k t with hξ
  have hB : ∀ a : k, ∃ b : place_type_measure_minkowski_constructions k k⟮t⟯, 0 < b.to_fin_conversion (ξ - algebraMap k k⟮t⟯ a) ∧
      b.to_fin_conversion (ξ - algebraMap k k⟮t⟯ a) = 1 := fun a => (property_of_element_c ht a).exists
  choose B hB using hB
  let res : k → k⟮t⟯ →ₗ[k] k := fun a =>
    { toFun := reduce_element k ξ (B a)
      map_add' := additive_char_p_frobenius_coefficients_3 hg (B a)
      map_smul' := fun c h => by
        rw [Algebra.smul_def, smul_linear_char_p_frobenius_coefficients hg, RingHom.id_apply, smul_eq_mul] }
  refine ⟨res, fun a => ?_, fun a g => ?_⟩
  · have hlt : (B a).1 (ξ - algebraMap k k⟮t⟯ a) < 1 := by
      have kernel_nonzero : ξ - algebraMap k k⟮t⟯ a ≠ 0 := fun e => hg.1 (by
        rw [sub_eq_zero.1 e]
        exact isAlgebraic_algebraMap _)
      exact ((B a).valuation_of_over_prime_positive kernel_nonzero).1 (hB a).1
    have h_ba_xi_le_one : (B a).1 ξ ≤ 1 := by
      rw [show ξ = (ξ - algebraMap k k⟮t⟯ a) + algebraMap k k⟮t⟯ a by ring]
      exact (B a).1.map_add_le hlt.le (valuation_unit_bound_valuation_derivation_degree _ a)
    refine ⟨hg.1, fun G D hD => ?_, fun b hb => ?_, fun b hb n hn => ?_⟩
    · have algebra_map_prod := hD a rfl
      have hdiff : (B a).1 (aeval ξ D - algebraMap k k⟮t⟯ (D.eval a)) < 1 := by
        have e : aeval ξ D - algebraMap k k⟮t⟯ (D.eval a) =
            (ξ - algebraMap k k⟮t⟯ a) * aeval ξ (D /ₘ (X - C a)) := by
          conv_lhs => rw [← modByMonic_add_div D (X - C a), modByMonic_X_sub_C_eq_C_eval]
          simp
        rw [e, map_mul]
        exact mul_lt_one_of_lt_of_le hlt (valuation_polynomial_eval_bound_valuation_derivation_degree _ h_ba_xi_le_one _)
      have h_obtain_mid : (B a).1 (aeval ξ D) ≤ 1 := valuation_polynomial_eval_bound_valuation_derivation_degree _ h_ba_xi_le_one _
      have one_le_ba_aeval : 1 ≤ (B a).1 (aeval ξ D) := by
        refine le_of_not_gt fun h => algebra_map_prod ?_
        rw [← (B a).valuation_residue_unique hdiff]
        exact ((B a).residue_map_eq_zero_iff h_obtain_mid).2 h
      refine vanishing_char_p_frobenius_coefficients hg (B a) ?_
      rw [map_mul, map_div₀]
      refine mul_le_one' ?_ (residue_valuation_le_one (B a) h_ba_xi_le_one)
      exact div_le_one_of_le₀ ((valuation_polynomial_eval_bound_valuation_derivation_degree _ h_ba_xi_le_one _).trans one_le_ba_aeval) zero_le
    · rw [Set.mem_singleton_iff.1 hb]
      change reduce_element k ξ (B a) _ = 1
      have := residue_of_inverse_power hg a 1 (B a) (hB a).1
      rw [pow_one] at this
      rw [this, (hB a).2]
      simp
    · rw [Set.mem_singleton_iff.1 hb]
      change reduce_element k ξ (B a) _ = 0
      rw [residue_of_inverse_power hg a n (B a) (hB a).1]
      simp only [show n ≠ 1 by omega, ↓reduceIte]
  · have height_of_finite_family_nonneg : t - algebraMap k K a ≠ 0 := fun e => ht.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    change _ = reduce_element k ξ (B a) _
    rw [← trivial_instance_under_hypothesis ht g (B a), eval_finite_support_sum]
    refine finsum_congr fun Q => ?_
    rw [finsum_eq_if]
    have hiff : (adjoin_simple_to_algebraic_closure t).residue_map_abbrev Q = B a ↔ Q.1 (t - algebraMap k K a) < 1 :=
      (residue_map_zero_iff_val_lt_one ht a Q (B a) (hB a).1).trans (Q.valuation_of_over_prime_positive height_of_finite_family_nonneg)
    by_cases h : Q.1 (t - algebraMap k K a) < 1
    · simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, h, hiff.2 h, ↓reduceIte]
    · simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, h, mt hiff.1 h, ↓reduceIte]
      simpa using smul_linear_char_p_frobenius_coefficients ht Q 0 0

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
