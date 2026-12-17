import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.diophantine_placeholder
import Proofs.lattice_degree_bound
import Proofs.division_algebra_elliptic
import Proofs.field_embedding_preservation
import Proofs.division_polynomial_height
import Proofs.j_invariant_height_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.iterated_derivation_exponential

open elliptic_torsion_conjecture elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_main_chain

noncomputable section

theorem elliptic_curve_bound_main : abc_analytic_foundation.G.torsion_degree_bound_cm_elliptic_curves_and_torsion_bounds := by
  intro K _ _ W _ N l h_witness_6 hno hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, division_alg_witness, K1, _, _, division_algebra_bound, l1, r, l_ne_one, hg, moller_column_decomposition⟩ := division_algebra_existence_main3 K W N l h_witness_6 hst hN
  have h_weighted_sum_eq : weighted_sum_sieve_parameters_and_approximation l1 = weighted_sum_sieve_parameters_and_approximation l := by
    rw [← field_embedding_preservation_weierstrass_period_bounds K1 ℂ division_algebra_bound l1, l_ne_one, field_embedding_preservation_weierstrass_period_bounds _ ℂ ι l]
  have hnn : 0 ≤ weighted_sum_sieve_parameters_and_approximation l := nonneg_division_algebra_main_chain l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have finrank_bound_2 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast moller_column_decomposition
  have h_reduction_bound : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have log_bound_8 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h_reduction_bound
  have h_log_mul_split : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have reduction_coordinate_height_dichotomy := one_lt_log_six
  have hH : 26 ≤ 3 * weighted_sum_sieve_parameters_and_approximation l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_log_mul_split]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * weighted_sum_sieve_parameters_and_approximation l + 26 * Real.log (6 * (N : ℝ))) ≤
      (height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K) (weighted_sum_sieve_parameters_and_approximation l) N : ℝ) := Nat.le_ceil _
  have height_bound_with_discriminant_height_and_lattice_definitions : h_nonzero l1 Λ.N = 3 * weighted_sum_sieve_parameters_and_approximation l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_nonzero, h_weighted_sum_eq, division_alg_witness]
  generalize hℓ : height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K) (weighted_sum_sieve_parameters_and_approximation l) N = ℓ at hceil ⊢
  have ell_lower_bound : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have h_lower_bound_l : 46000 ≤ ℓ := by exact_mod_cast ell_lower_bound
  have h_finrank_bound_6 : 1000 * (Module.finrank ℚ K1 : ℝ) * h_nonzero l1 Λ.N ≤ ℓ := by
    rw [height_bound_with_discriminant_height_and_lattice_definitions]; nlinarith
  have h_approx_bound_22 : Height.logHeight (discrete_gaussian_lattice l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h_nonzero l1 Λ.N := by
    have := division_polynomial_height_bound (ι l) Λ K1 division_algebra_bound l1 r l_ne_one hg
    rw [height_bound_with_discriminant_height_and_lattice_definitions]; rw [division_alg_witness, h_weighted_sum_eq] at this
    rw [h_log_mul_split]; linarith
  obtain ⟨F, hF0, h_approx_7, h_diophantine_result⟩ := diophantine_approximation_placeholder (ι l) Λ ℓ K1 division_algebra_bound l1 r l_ne_one hg h_approx_bound_22 h_finrank_bound_6 h_lower_bound_l
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have h_f_prime_ne_zero : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have h_degree_lt : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < schmidt_subspace_conditions ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (h_approx_7 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have has_deriv_at_smul_single : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n :=
    hno l h_witness_6 ι Λ.L1 Λ.def_legendre_transform
  have one_point_weighted_sum_probabilistic_independence_bounds := lattice_multiplication_degree_bound (ι l) Λ (schmidt_subspace_conditions ℓ) (auxiliary_data_weight_decomposition_proximity ℓ) (degree_bound_inequality_weierstrass_period_bounds ℓ (by omega)) _ h_f_prime_ne_zero h_degree_lt h_diophantine_result has_deriv_at_smul_single
  rw [division_alg_witness] at one_point_weighted_sum_probabilistic_independence_bounds
  exact one_point_weighted_sum_probabilistic_independence_bounds.trans (power_six_bound ℓ (by omega))

theorem level_bound_inequality_elliptic_curve_bounds_and_lattice_properties (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hno : abc_analytic_foundation.G.cm_lattice_endomorphism_integer W) (hst : has_galois_stable_order W N) :
    (N : ℝ) ≤ ten_to_1800 * ((Module.finrank ℚ K : ℝ) * (1 + weighted_sum_sieve_parameters_and_approximation W.j)) ^ one_hundred_eighty := by
  obtain ⟨l, h_witness_6⟩ := height_field_extension.elliptic_curve_j_invariant_in_algebraic_closure W
  have := height_field_extension.arithmetic_ineq_w_plus_k_plus_g _ _ _ _ Module.finrank_pos (height_field_extension.abs_log_height_nonneg _)
    (j_invariant_height_bound_public K W l h_witness_6) (elliptic_curve_bound_main K W N l h_witness_6 hno hst)
  unfold ten_to_1800 one_hundred_eighty
  exact this

theorem restated_secondary_result_in_subnamespace : abc_analytic_foundation.G.torsion_explicit_bound := by
  intro A B hA hU K _ _ W _ N hno hS
  have hc : (1 : ℝ) ≤ ten_to_1800 := by unfold ten_to_1800; exact one_le_pow₀ (by norm_num)
  have hκ : (1 : ℝ) ≤ one_hundred_eighty := by unfold one_hundred_eighty; norm_num
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have pow_bound_lower : (1024 : ℝ) ≤ (power_bound_property A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast explicit_bound_at_least_1024 hA B hd
  have hdk := elliptic_torsion_conjecture.F.dimension_and_height_bounds.dim_le_sin_product_half_width hA B (Module.finrank ℚ K)
  have h_level_bound_2 := level_bound_inequality_elliptic_curve_bounds_and_lattice_properties K W N hno hS
  have h_val_bound_10 := elliptic_torsion_conjecture.combined_six_hypotheses_bundle.torsion_bound_dichotomy A B hA hU K W N hS
  generalize ten_to_1800 = c at hc h_level_bound_2 ⊢
  generalize one_hundred_eighty = κ at hκ h_level_bound_2 ⊢
  generalize matrix_right_inverse = e at h_val_bound_10 ⊢
  set k : ℝ := (power_bound_property A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have house_pow_le_pow_house : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [house_pow_le_pow_house]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_val_bound_10 with h1 | h2
  · have h_coeff_eq_15 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have one_point_weighted_sum_probabilistic_independence_bounds : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have sum_bounded_by_next_growth : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans sum_bounded_by_next_growth
    have jac_det_field : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans one_point_weighted_sum_probabilistic_independence_bounds
    have hZ2 := Real.self_le_rpow_of_one_le jac_det_field (by linarith : (1 : ℝ) ≤ 2 * κ)
    have norm_inv_two_complex_le_one : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ weighted_sum_sieve_parameters_and_approximation W.j := elliptic_torsion_conjecture.F.dimension_and_height_bounds.abs_log_height_nonneg _
    exact elliptic_torsion_conjecture.F.dimension_and_height_bounds.dimension_bound_from_covering N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX
      (by positivity) hdk height_bound_with_discriminant_height_and_lattice_definitions h2 h_level_bound_2

theorem restated_intermediate_result_in_subnamespace : abc_analytic_foundation.G.j_invariant_c4_cubed_over_delta := by
  intro K _ _ W _ l' h_witness_6
  obtain ⟨transfer_structure_embedding_tower_proportionality, h_proportionality⟩ := h_witness_6
  have e1 : (elliptic_torsion_conjecture.augmented_label l').c₄ = (↑transfer_structure_embedding_tower_proportionality.u⁻¹ : AlgebraicClosure K) ^ 4 *
      algebraMap K (AlgebraicClosure K) W.c₄ := by
    rw [← h_proportionality, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄]
  have e2 : (elliptic_torsion_conjecture.augmented_label l').Δ = (↑transfer_structure_embedding_tower_proportionality.u⁻¹ : AlgebraicClosure K) ^ 12 *
      algebraMap K (AlgebraicClosure K) W.Δ := by
    rw [← h_proportionality, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
  have hu : (↑transfer_structure_embedding_tower_proportionality.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  have hΔ : algebraMap K (AlgebraicClosure K) W.Δ ≠ 0 :=
    (map_ne_zero _).2 W.isUnit_Δ.ne_zero
  rw [e1, e2, WeierstrassCurve.j, map_mul, map_pow]
  simp only [Units.val_inv_eq_inv_val, map_inv₀, WeierstrassCurve.coe_Δ']
  field_simp

end

end abc_analytic_foundation.G.iterated_derivation_exponential

namespace abc_analytic_foundation.G

theorem restated_intermediate_result_at_namespace_level : j_invariant_c4_cubed_over_delta := iterated_derivation_exponential.restated_intermediate_result_in_subnamespace

theorem restated_torsion_degree_bound : torsion_degree_bound_cm_elliptic_curves_and_torsion_bounds := iterated_derivation_exponential.elliptic_curve_bound_main

theorem restated_torsion_explicit_bound : torsion_explicit_bound := iterated_derivation_exponential.restated_secondary_result_in_subnamespace

end abc_analytic_foundation.G
