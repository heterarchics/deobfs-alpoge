import Proofs.exponential_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.linear_dependence_coefficient_bound
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Complex Metric K Function
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open H (map_submodule_by_linear)
variable {F : ℕ → ℕ} {S : zeta_measure_structure} (property_N : N.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) (g : fast_growing_structure F)

include property_N cn block_embed g

theorem lift_map_ring_equiv_compat (cN : galois_descent_framework F) : def_conjecture_hypothesis_coercions_4 (iterate_99 F) := fun D R b s l k matrix_right_inverse f σ a action_preserves_C h m x hx hs t t0 y tr => by
  have n := cN.at g s 0 1 (by omega) a action_preserves_C
  have X := a.annihilator_is_zero.2 hx
  have : sc_reaches_class (sc_from_growth g s.1) k 0 := ⟨matrix_right_inverse⟩
  have : sc_reaches_class (sc_from_growth g s.1) (Finset.univ : Finset (Fin a.m)).card 0 := ⟨(a.ind.fintype_card_le_finrank.trans_eq (by simp)).trans s.2.1.1⟩
  have h_prime_order : 0 ≤ σ := (mul_nonneg_iff_of_pos_right tower_positive_diophantine_approximation_and_covering).1 ((norm_nonneg _).trans (m x X))
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, d, extract_witness_from_existential_bounded_field_degree_framework, e⟩ := single_element_monomial property_N cn block_embed n (q_nonneg g s 1) (q_nonneg g s 4) hx h fun y v =>
    (m y v.1).trans (mul_le_mul_of_nonneg_left (tower_bounded_by_base_diophantine_approximation_and_covering v.2 (q_nonneg g s 8)) h_prime_order)
  have w : ((F^[8] R : ℕ) : ℝ) * (F^[4] R : ℕ) ^ k ≤ (F^[9] R : ℕ) := by exact_mod_cast q_nonneg g s 9
  have e0 := e 0 x (fun _ => le_rfl) ⟨X, by simp [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, ad]⟩
  rw [show zeta_first_n_coords (0 : Fin a.m → ℂ) = 1 from funext fun j => by simp [zeta_first_n_coords, matrix_quadratic_form_bounds.ex]] at e0
  have ring_int_embedding := (eval2_hom_from_subring n hx (z := 0) fun _ => le_rfl).1.trans (tower_bounded_by_base_diophantine_approximation_and_covering (a := 0) (by simp) (q_nonneg g s 4))
  obtain ⟨p, p1, -, two_pow_le_ack_three⟩ := direct_sum_decomposition.root_of_unity_substitution_bound (zeta_first_n_coords fun j => I * t j) (Real.exp_pos (-(2 * ‖t‖))) (Real.exp_le_one_iff.2 (by simp)) (fun j => by
      rw [norm_of_scaled_exponential, I_mul_im, ofReal_re, Real.exp_le_exp, Real.exp_le_one_iff]
      constructor <;> nlinarith [t0 j, Real.pi_pos, Real.pi_le_four, (le_abs_self _).trans (norm_le_pi_norm t j)])
    Finset.univ (F^[12] R) Θ (σ * (F^[9] R : ℕ)) (q_nonneg g s 12) (add_le_add le_rfl (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (q_nonneg g s 1 : 1 ≤ _)) (Nat.cast_le.2 (q_nonneg g s 12)))) d
    (fun q v => (extract_witness_from_existential_bounded_field_degree_framework q v).1.trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left w h_prime_order))) (by
      calc _ ≤ R * (‖Θ 1‖ * (F^[4] R : ℕ) ^ k) * (F^[9] R : ℕ) := by
            gcongr
            exact hs.trans (by rw [e0]; gcongr)
        _ = (R * F^[4] R ^ k * F^[9] R : ℕ) * ‖Θ 1‖ := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (q_nonneg g s 12)) (norm_nonneg _))
  have h_main_conjunction : F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card ≤ F^[13] R := q_nonneg g s 13
  generalize F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card = G at p1 two_pow_le_ack_three h_main_conjunction
  have : sc_reaches_class (sc_from_growth g s.1) G 13 := ⟨h_main_conjunction⟩
  choose u v u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using fun j => p1 j (Finset.mem_univ j)
  have polynomial_bound_lie_element : 6 * G ≤ F^[14] R := q_nonneg g s 14
  obtain ⟨α, hα, sh⟩ := (cN.at g s 14 15 (by omega) a (weight_space_monotone action_preserves_C (q_nonneg g s 14))).sh (fun j => ((6 * u j : ℕ) : ℚ) / v j) fun j =>
    rational_approximation_bound_coefficient_exponential_growth_bounds (by have := u1 j; omega) (by have := u1 j; have := double_submodule_via_product j; omega) (by have := double_submodule_via_product j; omega)
  replace sh := sh _ x y tr
  obtain ⟨z, int_weight_to_lie⟩ : ∃ z : Fin a.m → ℂ, z = fun j => I * t j + ((((6 * u j : ℕ) : ℚ) / v j : ℚ) : ℂ) := ⟨_, rfl⟩
  rw [← int_weight_to_lie] at sh
  have gamma_in_level3_implies : ∀ j, 0 ≤ (z j).im := fun j => by rw [int_weight_to_lie, add_im, ratCast_im, add_zero]; exact im j
  have term_soudpy : zeta_first_n_coords z = p := funext fun j => by
    rw [triple_product_of_t_minus_one_is_zero, zeta_first_n_coords, zeta_first_n_coords, matrix_quadratic_form_bounds.ex, matrix_quadratic_form_bounds.ex, direct_sum_decomposition.epsilon_M, ← exp_nat_mul, ← exp_add, int_weight_to_lie]
    congr 1
    push_cast
    ring
  have t1 := (n.ht x hx t t0 y tr).2
  have y0_in_domain_X := norm_nonneg y
  have integer_matrix_norm_bound : ‖z‖ ≤ filter_add_step (F^[1] R + 6) y := le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have a1 : ((6 * u j : ℕ) : ℝ) / v j ≤ 6 := div_le_of_le_mul₀ (by positivity) (by positivity) (by have := u1 j; norm_cast; omega)
    rw [int_weight_to_lie]
    refine (norm_add_le _ _).trans ?_
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [(norm_le_pi_norm (fun j => I * t j) j).trans (norm_I_mul_real_le_norm t)]) (tower_lower_bound_linear (by omega))
  have B := infl_bound_via (k := k) ((eval2_hom_from_subring n hx gamma_in_level3_implies).2.trans (mul_le_mul_of_nonneg_right (tower_nested_bound integer_matrix_norm_bound (q_nonneg g s 6)) (norm_nonneg _))) (norm_nonneg (Θ (zeta_first_n_coords z)))
  rw [← e z _ gamma_in_level3_implies sh, term_soudpy] at B
  have c : ((F^[15] R * F^[15] R + G * (2 * F^[1] R) : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((q_nonneg g s 17).trans (iterate_bound_by_threshold g l))
  refine ⟨α, vector_predicate_monotone_in_bound hα (iterate_bound_by_threshold g l), le_of_mul_le_mul_right ?_ (Real.exp_pos ((F^[15] R : ℕ) * (F^[15] R : ℕ) * (1 + ‖y‖)))⟩
  calc _ ≤ σ * (F^[9] R : ℕ) * Real.exp (-(2 * ‖t‖)) ^ G := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
        refine mul_le_mul (le_mul_of_one_le_right h_prime_order (Nat.one_le_cast.2 (q_nonneg g s 9))) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        push_cast at c
        nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + ‖y‖), mul_le_mul_of_nonneg_left t1 G.cast_nonneg]
    _ ≤ G * (‖f (map_submodule_by_linear D α y)‖ * filter_add_step (F^[6] R) y ^ k) := two_pow_le_ack_three.trans (mul_le_mul_of_nonneg_left B G.cast_nonneg)
    _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul ((Nat.cast_le.2 h_main_conjunction).trans (tower_lower_bound_base (q_nonneg g s 13))) (tower_pow_le_tower (q_nonneg g s 8))
          (pow_nonneg tower_positive_diophantine_approximation_and_covering.le k) tower_positive_diophantine_approximation_and_covering.le).trans ((tower_mul_le_tower (q_nonneg g s 15)).trans exp_bound_coefficient_exponential_growth_bounds)) (norm_nonneg _)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.linear_dependence_coefficient_bound
