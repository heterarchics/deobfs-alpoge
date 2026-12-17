import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V.derivation_extension

variable {product_finite_type : Type} [Field product_finite_type] (d e : Derivation ℤ (RatFunc product_finite_type) (RatFunc product_finite_type))

theorem derivation_two_is_zero_derivation_extension (D : Derivation ℤ (RatFunc product_finite_type) (RatFunc product_finite_type)) : D (2 : RatFunc product_finite_type) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem derivation_three_is_zero (D : Derivation ℤ (RatFunc product_finite_type) (RatFunc product_finite_type)) : D (3 : RatFunc product_finite_type) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem torsion_map_compatibility (quadratic_limit_function residue_ring_hom_residue_ring_homomorphism lie_subalgebra_construction X F weighted_summable_submodule : RatFunc product_finite_type) (h_g_bound_2 : d F = weighted_summable_submodule) (h_q_in_omega_set : d quadratic_limit_function = 0) (hdr : d residue_ring_hom_residue_ring_homomorphism = 0)
    (hdn : d lie_subalgebra_construction = 0) (hV2 : F * d X ^ 2 = lie_subalgebra_construction * (X ^ 3 - 3 * quadratic_limit_function * X + 2 * residue_ring_hom_residue_ring_homomorphism)) (hX1 : d X ≠ 0) :
    weighted_summable_submodule * d X + 2 * F * d (d X) = 3 * lie_subalgebra_construction * (X ^ 2 - quadratic_limit_function) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, h_g_bound_2, h_q_in_omega_set, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem mixed_sub (x log_house weighted_root_sum quadratic_limit_function residue_ring_hom_residue_ring_homomorphism lie_subalgebra_construction recursive_sequence_def nat_index_eq pair_two_eq_add relation_module X F weighted_summable_submodule : RatFunc product_finite_type)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d log_house = 0) (slope_eq_lambda : e log_house = 1)
    (h_q_in_omega_set : d quadratic_limit_function = 0) (heq : e quadratic_limit_function = 2 * quadratic_limit_function * nat_index_eq - 2 * residue_ring_hom_residue_ring_homomorphism * pair_two_eq_add)
    (hdr : d residue_ring_hom_residue_ring_homomorphism = 0) (positive_definite_lattice_reduction_holds : e residue_ring_hom_residue_ring_homomorphism = 3 * residue_ring_hom_residue_ring_homomorphism * nat_index_eq - 3 * quadratic_limit_function ^ 2 * pair_two_eq_add)
    (hdn : d lie_subalgebra_construction = 0) (lift_zeros_mod_nilpotent : e lie_subalgebra_construction = 0) (hda : d recursive_sequence_def = 0) (h_d_ceiling_zero : d nat_index_eq = 0) (d_degree_zero : d pair_two_eq_add = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - log_house)) (spectrum_map_composition : weighted_summable_submodule = 3 * x ^ 2 - 2 * (1 + log_house) * x + log_house)
    (hV1 : X = x + weighted_root_sum - (weighted_summable_submodule * relation_module + 2 * F * d relation_module))
    (hV2 : F * d X ^ 2 = lie_subalgebra_construction * (X ^ 3 - 3 * quadratic_limit_function * X + 2 * residue_ring_hom_residue_ring_homomorphism))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * recursive_sequence_def * log_house * (log_house - 1) = 1) :
    weighted_summable_submodule * ((e X - (pair_two_eq_add * X ^ 2 + nat_index_eq * X - 2 * quadratic_limit_function * pair_two_eq_add) + 2 * recursive_sequence_def * x * (x - 1) * d X -
                                   pair_two_eq_add * F * relation_module * d X) / (d X * F)) +
      2 * F * d ((e X - (pair_two_eq_add * X ^ 2 + nat_index_eq * X - 2 * quadratic_limit_function * pair_two_eq_add) + 2 * recursive_sequence_def * x * (x - 1) * d X -
          pair_two_eq_add * F * relation_module * d X) / (d X * F)) =
      (nat_index_eq - pair_two_eq_add * weighted_root_sum - 2 * recursive_sequence_def * log_house) + (2 * recursive_sequence_def - pair_two_eq_add) * x := by
  have h_g_bound_2 : d F = weighted_summable_submodule := by
    rw [hF, spectrum_map_composition]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, slope_eq_lambda]
    ring
  have subalgebra_from_hypotheses_2 := torsion_map_compatibility d quadratic_limit_function residue_ring_hom_residue_ring_homomorphism lie_subalgebra_construction X F weighted_summable_submodule h_g_bound_2 h_q_in_omega_set hdr hdn hV2 hX1
  have e2_intertwining := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, heF, heq, positive_definite_lattice_reduction_holds, lift_zeros_mod_nilpotent, ← hcomm X] at e2_intertwining
  obtain ⟨z, z_def⟩ : ∃ z, z = (e X - (pair_two_eq_add * X ^ 2 + nat_index_eq * X - 2 * quadratic_limit_function * pair_two_eq_add) + 2 * recursive_sequence_def * x * (x - 1) * d X -
      pair_two_eq_add * F * relation_module * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← z_def]
  have hz : z * (d X * F) = e X - (pair_two_eq_add * X ^ 2 + nat_index_eq * X - 2 * quadratic_limit_function * pair_two_eq_add) + 2 * recursive_sequence_def * x * (x - 1) * d X -
      pair_two_eq_add * F * relation_module * d X := by
    rw [z_def]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have det_nonzero := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, h_g_bound_2, hdx, h_q_in_omega_set, hda, h_d_ceiling_zero, d_degree_zero] at det_nonzero
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * det_nonzero +
    (-z * F * d X + 2 * recursive_sequence_def * x * (x - 1) * d X - pair_two_eq_add * F * relation_module * d X) * subalgebra_from_hypotheses_2 -
    3 * lie_subalgebra_construction * (X ^ 2 - quadratic_limit_function) * hz + e2_intertwining - (3 * pair_two_eq_add * X + 3 * nat_index_eq) * hV2 - pair_two_eq_add * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF spectrum_map_composition
  ring1

theorem extended_function_space_existence (x log_house weighted_root_sum quadratic_limit_function lie_subalgebra_construction recursive_sequence_def relation_module X F weighted_summable_submodule : RatFunc product_finite_type)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d log_house = 0) (slope_eq_lambda : e log_house = 1)
    (hdn : d lie_subalgebra_construction = 0) (factorial_smul_divided_power : d weighted_root_sum = 0) (hda : d recursive_sequence_def = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - log_house)) (spectrum_map_composition : weighted_summable_submodule = 3 * x ^ 2 - 2 * (1 + log_house) * x + log_house)
    (hV1 : X = x + weighted_root_sum - (weighted_summable_submodule * relation_module + 2 * F * d relation_module))
    (subalgebra_from_hypotheses_2 : weighted_summable_submodule * d X + 2 * F * d (d X) = 3 * lie_subalgebra_construction * (X ^ 2 - quadratic_limit_function))
    (hη : e X = (2 * recursive_sequence_def * X ^ 2 + 2 * recursive_sequence_def * (weighted_root_sum + log_house) * X - 2 * quadratic_limit_function * (2 * recursive_sequence_def)) -
      2 * recursive_sequence_def * x * (x - 1) * d X + 2 * recursive_sequence_def * F * relation_module * d X)
    (hn : lie_subalgebra_construction ≠ 0) (ha : 2 * recursive_sequence_def * log_house * (log_house - 1) = 1) :
    weighted_summable_submodule * (e relation_module + recursive_sequence_def * (d X / lie_subalgebra_construction + (X + 3 * x - 2 - weighted_root_sum) * relation_module + 2 * x * (x - 1) * d relation_module - 1)) +
      2 * F * d (e relation_module + recursive_sequence_def * (d X / lie_subalgebra_construction + (X + 3 * x - 2 - weighted_root_sum) * relation_module + 2 * x * (x - 1) * d relation_module - 1)) =
      (e weighted_root_sum - recursive_sequence_def * (weighted_root_sum ^ 2 + 2 * log_house * weighted_root_sum + log_house - quadratic_limit_function)) + 0 * x := by
  have h_g_bound_2 : d F = weighted_summable_submodule := by
    rw [hF, spectrum_map_composition]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, slope_eq_lambda]
    ring
  have h_d_weighted_sum_eq : d weighted_summable_submodule = 6 * x - 2 * (1 + log_house) := by
    rw [spectrum_map_composition]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have h_weighted_sum : e weighted_summable_submodule = -(2 * x - 1) := by
    rw [spectrum_map_composition]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, slope_eq_lambda]
    ring
  have congr_e := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_is_zero_derivation_extension, smul_eq_mul, hex, heF, h_weighted_sum,
    ← hcomm relation_module] at congr_e
  have h_congr_d := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_is_zero_derivation_extension, smul_eq_mul, hdx, factorial_smul_divided_power, h_g_bound_2, h_d_weighted_sum_eq] at h_congr_d
  have hinv : lie_subalgebra_construction * lie_subalgebra_construction⁻¹ = 1 := mul_inv_cancel₀ hn
  have submodule_eq_x : weighted_summable_submodule * (d X * lie_subalgebra_construction⁻¹) + 2 * F * (d (d X) * lie_subalgebra_construction⁻¹) = 3 * (X ^ 2 - quadratic_limit_function) := by
    linear_combination lie_subalgebra_construction⁻¹ * subalgebra_from_hypotheses_2 + 3 * (X ^ 2 - quadratic_limit_function) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, derivation_two_is_zero_derivation_extension,
    derivation_three_is_zero, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, factorial_smul_divided_power, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at h_congr_d submodule_eq_x hη ⊢
  subst h_congr_d
  subst hV1
  subst hF spectrum_map_composition
  linear_combination congr_e - hη + recursive_sequence_def * submodule_eq_x - ((2 * x - 1) * relation_module + 2 * x * (x - 1) * d relation_module) * ha

end elliptic_torsion_conjecture.V.derivation_extension
