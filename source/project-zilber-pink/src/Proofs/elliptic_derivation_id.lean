import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V.derivation_extension

variable {saturation_set : Type} [Field saturation_set] (d e : Derivation ℤ (RatFunc saturation_set) (RatFunc saturation_set))

theorem derivation_two_is_zero_derivation_extension (D : Derivation ℤ (RatFunc saturation_set) (RatFunc saturation_set)) : D (2 : RatFunc saturation_set) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem derivation_three_is_zero (D : Derivation ℤ (RatFunc saturation_set) (RatFunc saturation_set)) : D (3 : RatFunc saturation_set) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem sufficient_conditions_for_equiv (to_rat_alg_hom basis_matrices lie_subalgebra_construction X F solve_linear_system : RatFunc saturation_set) (h_g_bound_2 : d F = solve_linear_system) (h_q_in_omega_set : d to_rat_alg_hom = 0) (hdr : d basis_matrices = 0)
    (hdn : d lie_subalgebra_construction = 0) (hV2 : F * d X ^ 2 = lie_subalgebra_construction * (X ^ 3 - 3 * to_rat_alg_hom * X + 2 * basis_matrices)) (hX1 : d X ≠ 0) :
    solve_linear_system * d X + 2 * F * d (d X) = 3 * lie_subalgebra_construction * (X ^ 2 - to_rat_alg_hom) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, h_g_bound_2, h_q_in_omega_set, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem mixed_sub (x log_house real_to_complex to_rat_alg_hom basis_matrices lie_subalgebra_construction recursive_sequence_def matrix_right_inverse matrix_left_inverse transfer_structure_linear_algebra_transfer X F solve_linear_system : RatFunc saturation_set)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d log_house = 0) (slope_eq_lambda : e log_house = 1)
    (h_q_in_omega_set : d to_rat_alg_hom = 0) (heq : e to_rat_alg_hom = 2 * to_rat_alg_hom * matrix_right_inverse - 2 * basis_matrices * matrix_left_inverse)
    (hdr : d basis_matrices = 0) (positive_definite_lattice_reduction_holds : e basis_matrices = 3 * basis_matrices * matrix_right_inverse - 3 * to_rat_alg_hom ^ 2 * matrix_left_inverse)
    (hdn : d lie_subalgebra_construction = 0) (lift_zeros_mod_nilpotent : e lie_subalgebra_construction = 0) (hda : d recursive_sequence_def = 0) (h_d_ceiling_zero : d matrix_right_inverse = 0) (d_degree_zero : d matrix_left_inverse = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - log_house)) (spectrum_map_composition : solve_linear_system = 3 * x ^ 2 - 2 * (1 + log_house) * x + log_house)
    (hV1 : X = x + real_to_complex - (solve_linear_system * transfer_structure_linear_algebra_transfer + 2 * F * d transfer_structure_linear_algebra_transfer))
    (hV2 : F * d X ^ 2 = lie_subalgebra_construction * (X ^ 3 - 3 * to_rat_alg_hom * X + 2 * basis_matrices))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * recursive_sequence_def * log_house * (log_house - 1) = 1) :
    solve_linear_system * ((e X - (matrix_left_inverse * X ^ 2 + matrix_right_inverse * X - 2 * to_rat_alg_hom * matrix_left_inverse) + 2 * recursive_sequence_def * x * (x - 1) * d X -
                           matrix_left_inverse * F * transfer_structure_linear_algebra_transfer * d X) / (d X * F)) +
      2 * F * d ((e X - (matrix_left_inverse * X ^ 2 + matrix_right_inverse * X - 2 * to_rat_alg_hom * matrix_left_inverse) + 2 * recursive_sequence_def * x * (x - 1) * d X -
          matrix_left_inverse * F * transfer_structure_linear_algebra_transfer * d X) / (d X * F)) =
      (matrix_right_inverse - matrix_left_inverse * real_to_complex - 2 * recursive_sequence_def * log_house) + (2 * recursive_sequence_def - matrix_left_inverse) * x := by
  have h_g_bound_2 : d F = solve_linear_system := by
    rw [hF, spectrum_map_composition]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, slope_eq_lambda]
    ring
  have subalgebra_from_hypotheses_2 := sufficient_conditions_for_equiv d to_rat_alg_hom basis_matrices lie_subalgebra_construction X F solve_linear_system h_g_bound_2 h_q_in_omega_set hdr hdn hV2 hX1
  have e2_intertwining := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, heF, heq, positive_definite_lattice_reduction_holds, lift_zeros_mod_nilpotent, ← hcomm X] at e2_intertwining
  obtain ⟨z, z_def⟩ : ∃ z, z = (e X - (matrix_left_inverse * X ^ 2 + matrix_right_inverse * X - 2 * to_rat_alg_hom * matrix_left_inverse) + 2 * recursive_sequence_def * x * (x - 1) * d X -
      matrix_left_inverse * F * transfer_structure_linear_algebra_transfer * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← z_def]
  have hz : z * (d X * F) = e X - (matrix_left_inverse * X ^ 2 + matrix_right_inverse * X - 2 * to_rat_alg_hom * matrix_left_inverse) + 2 * recursive_sequence_def * x * (x - 1) * d X -
      matrix_left_inverse * F * transfer_structure_linear_algebra_transfer * d X := by
    rw [z_def]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have det_nonzero := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, h_g_bound_2, hdx, h_q_in_omega_set, hda, h_d_ceiling_zero, d_degree_zero] at det_nonzero
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * det_nonzero +
    (-z * F * d X + 2 * recursive_sequence_def * x * (x - 1) * d X - matrix_left_inverse * F * transfer_structure_linear_algebra_transfer * d X) * subalgebra_from_hypotheses_2 -
    3 * lie_subalgebra_construction * (X ^ 2 - to_rat_alg_hom) * hz + e2_intertwining - (3 * matrix_left_inverse * X + 3 * matrix_right_inverse) * hV2 - matrix_left_inverse * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF spectrum_map_composition
  ring1

theorem matrix_inverse_approximation (x log_house real_to_complex to_rat_alg_hom lie_subalgebra_construction recursive_sequence_def transfer_structure_linear_algebra_transfer X F solve_linear_system : RatFunc saturation_set)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d log_house = 0) (slope_eq_lambda : e log_house = 1)
    (hdn : d lie_subalgebra_construction = 0) (factorial_smul_divided_power : d real_to_complex = 0) (hda : d recursive_sequence_def = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - log_house)) (spectrum_map_composition : solve_linear_system = 3 * x ^ 2 - 2 * (1 + log_house) * x + log_house)
    (hV1 : X = x + real_to_complex - (solve_linear_system * transfer_structure_linear_algebra_transfer + 2 * F * d transfer_structure_linear_algebra_transfer))
    (subalgebra_from_hypotheses_2 : solve_linear_system * d X + 2 * F * d (d X) = 3 * lie_subalgebra_construction * (X ^ 2 - to_rat_alg_hom))
    (hη : e X = (2 * recursive_sequence_def * X ^ 2 + 2 * recursive_sequence_def * (real_to_complex + log_house) * X - 2 * to_rat_alg_hom * (2 * recursive_sequence_def)) -
      2 * recursive_sequence_def * x * (x - 1) * d X + 2 * recursive_sequence_def * F * transfer_structure_linear_algebra_transfer * d X)
    (hn : lie_subalgebra_construction ≠ 0) (ha : 2 * recursive_sequence_def * log_house * (log_house - 1) = 1) :
    solve_linear_system * (e transfer_structure_linear_algebra_transfer + recursive_sequence_def * (d X / lie_subalgebra_construction + (X + 3 * x - 2 - real_to_complex) * transfer_structure_linear_algebra_transfer + 2 * x * (x - 1) * d transfer_structure_linear_algebra_transfer - 1)) +
      2 * F * d (e transfer_structure_linear_algebra_transfer + recursive_sequence_def * (d X / lie_subalgebra_construction + (X + 3 * x - 2 - real_to_complex) * transfer_structure_linear_algebra_transfer + 2 * x * (x - 1) * d transfer_structure_linear_algebra_transfer - 1)) =
      (e real_to_complex - recursive_sequence_def * (real_to_complex ^ 2 + 2 * log_house * real_to_complex + log_house - to_rat_alg_hom)) + 0 * x := by
  have h_g_bound_2 : d F = solve_linear_system := by
    rw [hF, spectrum_map_composition]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, slope_eq_lambda]
    ring
  have h_d_weighted_sum_eq : d solve_linear_system = 6 * x - 2 * (1 + log_house) := by
    rw [spectrum_map_composition]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have h_weighted_sum : e solve_linear_system = -(2 * x - 1) := by
    rw [spectrum_map_composition]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_is_zero_derivation_extension, derivation_three_is_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, slope_eq_lambda]
    ring
  have congr_e := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_is_zero_derivation_extension, smul_eq_mul, hex, heF, h_weighted_sum,
    ← hcomm transfer_structure_linear_algebra_transfer] at congr_e
  have h_congr_d := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_is_zero_derivation_extension, smul_eq_mul, hdx, factorial_smul_divided_power, h_g_bound_2, h_d_weighted_sum_eq] at h_congr_d
  have hinv : lie_subalgebra_construction * lie_subalgebra_construction⁻¹ = 1 := mul_inv_cancel₀ hn
  have submodule_eq_x : solve_linear_system * (d X * lie_subalgebra_construction⁻¹) + 2 * F * (d (d X) * lie_subalgebra_construction⁻¹) = 3 * (X ^ 2 - to_rat_alg_hom) := by
    linear_combination lie_subalgebra_construction⁻¹ * subalgebra_from_hypotheses_2 + 3 * (X ^ 2 - to_rat_alg_hom) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, derivation_two_is_zero_derivation_extension,
    derivation_three_is_zero, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, factorial_smul_divided_power, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at h_congr_d submodule_eq_x hη ⊢
  subst h_congr_d
  subst hV1
  subst hF spectrum_map_composition
  linear_combination congr_e - hη + recursive_sequence_def * submodule_eq_x - ((2 * x - 1) * transfer_structure_linear_algebra_transfer + 2 * x * (x - 1) * d transfer_structure_linear_algebra_transfer) * ha

end elliptic_torsion_conjecture.V.derivation_extension
