import Proofs.submodule_rank_pair_property
import Proofs.submodule_rank_frame_pair

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module submodule_rank_nullity_projections

theorem pair_main_result_pair_lattice_reduction_properties_4 : combined_properties_implies_hundredth_power_rank := by
  intro hL hS hB hO k F F' _ _ _ _ _ _ _ X X' g U left_kernel_of_one_minus_eps c hc lam_ge_hundred h_finrank_bound_7
  obtain ⟨squared_polynomial_bound, kaehler_diff_rank_snd⟩ := left_kernel_of_one_minus_eps.genus_2
  have hUf : FiniteDimensional k U := frame_pair_implies_finite_dimensional hL left_kernel_of_one_minus_eps
  have h_sign_zmod2 : FiniteDimensional k (U ^ 100 : Submodule k (F × F')) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hUf).pow 100)
  have hinj : ∀ V ≤ U, finrank k (V.map (LinearMap.fst k F F')) = finrank k V ∧
      finrank k (V.map (LinearMap.snd k F F')) = finrank k V := by
    intro V hV
    have : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
    have h1 := rank_nullity_submodule_submodule_valuation_rank (LinearMap.fst k F F') V
    have h2 := rank_nullity_submodule_submodule_valuation_rank (LinearMap.snd k F F') V
    have e1 : (LinearMap.ker (LinearMap.fst k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact left_kernel_of_one_minus_eps.inj u (hV hu2) (Or.inl hu1)
    have e2 : (LinearMap.ker (LinearMap.snd k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact left_kernel_of_one_minus_eps.inj u (hV hu2) (Or.inr hu1)
    rw [e1, finrank_bot] at h1
    rw [e2, finrank_bot] at h2
    omega
  obtain ⟨extension_defect, threshold_bound_indexing_construction⟩ := hinj U le_rfl
  have padic_val_bound : U.map (LinearMap.fst k F F') ≤ X.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (left_kernel_of_one_minus_eps.le hu).1
  have h_card_sum_2 : U.map (LinearMap.snd k F F') ≤ X'.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (left_kernel_of_one_minus_eps.le hu).2
  obtain ⟨E, hE, h_exists_22, h_result_32⟩ := hB k F X (U.map (LinearMap.fst k F F')) c padic_val_bound
    (by rw [squared_polynomial_bound, extension_defect]; omega) (by rw [squared_polynomial_bound]; omega)
  obtain ⟨E', h_k_exists, h_extension_4, h_extension_9⟩ := hB k F' X' (U.map (LinearMap.snd k F F')) c h_card_sum_2
    (by rw [kaehler_diff_rank_snd, threshold_bound_indexing_construction]; omega) (by rw [kaehler_diff_rank_snd]; omega)
  have h1 := hO k F X (U.map (LinearMap.fst k F F')) (U.map (LinearMap.fst k F F')) c E padic_val_bound le_rfl
    (by rw [squared_polynomial_bound, extension_defect]; omega) (by rw [squared_polynomial_bound]; omega) hE (by rw [extension_defect]; omega) h_exists_22 h_result_32
  rw [show U.map (LinearMap.fst k F F') ^ 95 * U.map (LinearMap.fst k F F') ^ 5 =
      (U ^ 100).map (LinearMap.fst k F F') by rw [fst_map_pow_eq_pow_map_fst, ← pow_add], squared_polynomial_bound] at h1
  obtain ⟨a, ha⟩ : ∃ a, finrank k U = 2 * g + 1 + a := ⟨finrank k U - (2 * g + 1), by omega⟩
  obtain ⟨V, hVU, E₁, hV, h_approx_condition, h_frobenius_lift, h_main_result_4⟩ := derivation_transfer hS a U ((2 : ℤ) • X.K + 0) E' left_kernel_of_one_minus_eps ha padic_val_bound h_k_exists
  have hV2 := (hinj V hVU).2
  have h2 := hO k F' X' (U.map (LinearMap.snd k F F')) (V.map (LinearMap.snd k F F')) c E' h_card_sum_2
    (Submodule.map_mono hVU) (by rw [kaehler_diff_rank_snd, threshold_bound_indexing_construction]; omega) (by rw [kaehler_diff_rank_snd]; omega) h_main_result_4
    (by rw [hV2]; omega) h_extension_4 h_extension_9
  rw [← snd_map_pow_eq_pow_map_snd, ← snd_map_pow_eq_pow_map_snd, ← product_map_snd_distributes, kaehler_diff_rank_snd] at h2
  have hT : (V ^ 95 * U ^ 5 : Submodule k (F × F')) ≤ U ^ 100 := by
    rw [show U ^ 100 = U ^ 95 * U ^ 5 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hVU 95) le_rfl
  have h3 : ((V ^ 95 * U ^ 5 : Submodule k (F × F')).map (LinearMap.fst k F F')) ≤
      bounded_element_submodule k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0)) := by
    rw [product_map_fst_distributes, fst_map_pow_eq_pow_map_fst, fst_map_pow_eq_pow_map_fst]
    refine (mul_le_mul' ?_ ?_).trans (ideal_product_le_sum hL _ _)
    · exact (pow_le_pow_left' h_frobenius_lift 95).trans (ideal_power_le_smul hL E₁ 95)
    · exact (pow_le_pow_left' padic_val_bound 5).trans (ideal_power_le_smul hL _ 5)
  have : FiniteDimensional k (bounded_element_submodule k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))) :=
    hL.h_finite_dim_7 k F _
  have h4 := Submodule.finrank_mono h3
  have h5 := ideal_finrank_bound hL (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))
  have reduction_coordinate_height_dichotomy := rank_inequality_submodule (LinearMap.fst k F F') hT
  have : FiniteDimensional k (V ^ 95 * U ^ 5 : Submodule k (F × F')) :=
    Submodule.finiteDimensional_of_le hT
  have h7 := Submodule.finrank_map_le (LinearMap.snd k F F') (V ^ 95 * U ^ 5 : Submodule k (F × F'))
  have h0 : (0 : divisor_data k F).degree_2 = 0 := Finsupp.sum_zero_index
  simp only [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, h0, hL.rank_formula_3 k F X, squared_polynomial_bound, le_max_iff] at h5 h_approx_condition
  push_cast at *
  omega

end bounded_height_framework.reduced_basis_valuation.Pair
