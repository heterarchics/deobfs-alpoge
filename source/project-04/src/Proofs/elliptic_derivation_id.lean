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

theorem derivative_identity_for_weierstrass_cubic (to_rat_alg_hom residue_ring_hom_residue_ring_homomorphism lie_subalgebra_construction X F weighted_summable_submodule : RatFunc product_finite_type) (h_g_bound_2 : d F = weighted_summable_submodule) (h_q_in_omega_set : d to_rat_alg_hom = 0) (hdr : d residue_ring_hom_residue_ring_homomorphism = 0)
    (hdn : d lie_subalgebra_construction = 0) (hV2 : F * d X ^ 2 = lie_subalgebra_construction * (X ^ 3 - 3 * to_rat_alg_hom * X + 2 * residue_ring_hom_residue_ring_homomorphism)) (hX1 : d X ≠ 0) :
    weighted_summable_submodule * d X + 2 * F * d (d X) = 3 * lie_subalgebra_construction * (X ^ 2 - to_rat_alg_hom) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, h_g_bound_2, h_q_in_omega_set, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem mixed_sub (x log_house weighted_root_sum to_rat_alg_hom residue_ring_hom_residue_ring_homomorphism lie_subalgebra_construction recursive_sequence_def large_exponent_constant degree_formula_local_embedding_approximation fiber_weighted_sum X F weighted_summable_submodule : RatFunc product_finite_type)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d log_house = 0) (slope_eq_lambda : e log_house = 1)
    (h_q_in_omega_set : d to_rat_alg_hom = 0) (heq : e to_rat_alg_hom = 2 * to_rat_alg_hom * large_exponent_constant - 2 * residue_ring_hom_residue_ring_homomorphism * degree_formula_local_embedding_approximation)
    (hdr : d residue_ring_hom_residue_ring_homomorphism = 0) (positive_definite_lattice_reduction_holds : e residue_ring_hom_residue_ring_homomorphism = 3 * residue_ring_hom_residue_ring_homomorphism * large_exponent_constant - 3 * to_rat_alg_hom ^ 2 * degree_formula_local_embedding_approximation)
    (hdn : d lie_subalgebra_construction = 0) (lift_zeros_mod_nilpotent : e lie_subalgebra_construction = 0) (hda : d recursive_sequence_def = 0) (h_d_ceiling_zero : d large_exponent_constant = 0) (d_degree_zero : d degree_formula_local_embedding_approximation = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - log_house)) (spectrum_map_composition_2 : weighted_summable_submodule = 3 * x ^ 2 - 2 * (1 + log_house) * x + log_house)
    (hV1 : X = x + weighted_root_sum - (weighted_summable_submodule * fiber_weighted_sum + 2 * F * d fiber_weighted_sum))
    (hV2 : F * d X ^ 2 = lie_subalgebra_construction * (X ^ 3 - 3 * to_rat_alg_hom * X + 2 * residue_ring_hom_residue_ring_homomorphism))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * recursive_sequence_def * log_house * (log_house - 1) = 1) :
    weighted_summable_submodule * ((e X - (degree_formula_local_embedding_approximation * X ^ 2 + large_exponent_constant * X - 2 * to_rat_alg_hom * degree_formula_local_embedding_approximation) + 2 * recursive_sequence_def * x * (x - 1) * d X -
                                   degree_formula_local_embedding_approximation * F * fiber_weighted_sum * d X) / (d X * F)) +
      2 * F * d ((e X - (degree_formula_local_embedding_approximation * X ^ 2 + large_exponent_constant * X - 2 * to_rat_alg_hom * degree_formula_local_embedding_approximation) + 2 * recursive_sequence_def * x * (x - 1) * d X -
          degree_formula_local_embedding_approximation * F * fiber_weighted_sum * d X) / (d X * F)) =
      (large_exponent_constant - degree_formula_local_embedding_approximation * weighted_root_sum - 2 * recursive_sequence_def * log_house) + (2 * recursive_sequence_def - degree_formula_local_embedding_approximation) * x := by
  have h_g_bound_2 : d F = weighted_summable_submodule := by
    rw [hF, spectrum_map_composition_2]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, slope_eq_lambda]
    ring
  have subalgebra_from_hypotheses := derivative_identity_for_weierstrass_cubic d to_rat_alg_hom residue_ring_hom_residue_ring_homomorphism lie_subalgebra_construction X F weighted_summable_submodule h_g_bound_2 h_q_in_omega_set hdr hdn hV2 hX1
  have e2_intertwining := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, heF, heq, positive_definite_lattice_reduction_holds, lift_zeros_mod_nilpotent, ← hcomm X] at e2_intertwining
  obtain ⟨z, z_def⟩ : ∃ z, z = (e X - (degree_formula_local_embedding_approximation * X ^ 2 + large_exponent_constant * X - 2 * to_rat_alg_hom * degree_formula_local_embedding_approximation) + 2 * recursive_sequence_def * x * (x - 1) * d X -
      degree_formula_local_embedding_approximation * F * fiber_weighted_sum * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← z_def]
  have hz : z * (d X * F) = e X - (degree_formula_local_embedding_approximation * X ^ 2 + large_exponent_constant * X - 2 * to_rat_alg_hom * degree_formula_local_embedding_approximation) + 2 * recursive_sequence_def * x * (x - 1) * d X -
      degree_formula_local_embedding_approximation * F * fiber_weighted_sum * d X := by
    rw [z_def]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have det_nonzero_2 := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, h_g_bound_2, hdx, h_q_in_omega_set, hda, h_d_ceiling_zero, d_degree_zero] at det_nonzero_2
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * det_nonzero_2 +
    (-z * F * d X + 2 * recursive_sequence_def * x * (x - 1) * d X - degree_formula_local_embedding_approximation * F * fiber_weighted_sum * d X) * subalgebra_from_hypotheses -
    3 * lie_subalgebra_construction * (X ^ 2 - to_rat_alg_hom) * hz + e2_intertwining - (3 * degree_formula_local_embedding_approximation * X + 3 * large_exponent_constant) * hV2 - degree_formula_local_embedding_approximation * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF spectrum_map_composition_2
  ring1

theorem transcendence_degree_bound_disjunction (x log_house weighted_root_sum to_rat_alg_hom lie_subalgebra_construction recursive_sequence_def fiber_weighted_sum X F weighted_summable_submodule : RatFunc product_finite_type)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d log_house = 0) (slope_eq_lambda : e log_house = 1)
    (hdn : d lie_subalgebra_construction = 0) (factorial_smul_divided_power : d weighted_root_sum = 0) (hda : d recursive_sequence_def = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - log_house)) (spectrum_map_composition_2 : weighted_summable_submodule = 3 * x ^ 2 - 2 * (1 + log_house) * x + log_house)
    (hV1 : X = x + weighted_root_sum - (weighted_summable_submodule * fiber_weighted_sum + 2 * F * d fiber_weighted_sum))
    (subalgebra_from_hypotheses : weighted_summable_submodule * d X + 2 * F * d (d X) = 3 * lie_subalgebra_construction * (X ^ 2 - to_rat_alg_hom))
    (hη : e X = (2 * recursive_sequence_def * X ^ 2 + 2 * recursive_sequence_def * (weighted_root_sum + log_house) * X - 2 * to_rat_alg_hom * (2 * recursive_sequence_def)) -
      2 * recursive_sequence_def * x * (x - 1) * d X + 2 * recursive_sequence_def * F * fiber_weighted_sum * d X)
    (hn : lie_subalgebra_construction ≠ 0) (ha : 2 * recursive_sequence_def * log_house * (log_house - 1) = 1) :
    weighted_summable_submodule * (e fiber_weighted_sum + recursive_sequence_def * (d X / lie_subalgebra_construction + (X + 3 * x - 2 - weighted_root_sum) * fiber_weighted_sum + 2 * x * (x - 1) * d fiber_weighted_sum - 1)) +
      2 * F * d (e fiber_weighted_sum + recursive_sequence_def * (d X / lie_subalgebra_construction + (X + 3 * x - 2 - weighted_root_sum) * fiber_weighted_sum + 2 * x * (x - 1) * d fiber_weighted_sum - 1)) =
      (e weighted_root_sum - recursive_sequence_def * (weighted_root_sum ^ 2 + 2 * log_house * weighted_root_sum + log_house - to_rat_alg_hom)) + 0 * x := by
  have h_g_bound_2 : d F = weighted_summable_submodule := by
    rw [hF, spectrum_map_composition_2]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, slope_eq_lambda]
    ring
  have h_d_weighted_sum_eq : d weighted_summable_submodule = 6 * x - 2 * (1 + log_house) := by
    rw [spectrum_map_composition_2]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have h_weighted_sum : e weighted_summable_submodule = -(2 * x - 1) := by
    rw [spectrum_map_composition_2]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, slope_eq_lambda]
    ring
  have congr_e := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_is_zero_derivation_extension, smul_eq_mul, hex, heF, h_weighted_sum,
    ← hcomm fiber_weighted_sum] at congr_e
  have h_congr_d := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_is_zero_derivation_extension, smul_eq_mul, hdx, factorial_smul_divided_power, h_g_bound_2, h_d_weighted_sum_eq] at h_congr_d
  have hinv : lie_subalgebra_construction * lie_subalgebra_construction⁻¹ = 1 := mul_inv_cancel₀ hn
  have submodule_eq_x : weighted_summable_submodule * (d X * lie_subalgebra_construction⁻¹) + 2 * F * (d (d X) * lie_subalgebra_construction⁻¹) = 3 * (X ^ 2 - to_rat_alg_hom) := by
    linear_combination lie_subalgebra_construction⁻¹ * subalgebra_from_hypotheses + 3 * (X ^ 2 - to_rat_alg_hom) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, derivation_two_is_zero_derivation_extension,
    derivation_three_is_zero, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, factorial_smul_divided_power, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at h_congr_d submodule_eq_x hη ⊢
  subst h_congr_d
  subst hV1
  subst hF spectrum_map_composition_2
  linear_combination congr_e - hη + recursive_sequence_def * submodule_eq_x - ((2 * x - 1) * fiber_weighted_sum + 2 * x * (x - 1) * d fiber_weighted_sum) * ha

end elliptic_torsion_conjecture.V.derivation_extension
