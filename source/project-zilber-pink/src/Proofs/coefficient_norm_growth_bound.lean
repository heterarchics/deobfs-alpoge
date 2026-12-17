import Proofs.exponential_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.linear_dependence_coefficient_bound
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Complex Metric K Function
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open H (map_submodule_by_linear)
variable {F : ℕ → ℕ} {S : zeta_measure_structure} (property_N : N.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) (g : fast_growing_structure F)

theorem coefficient_norm_bound_coefficient_exponential_growth_bounds {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {i} (h : {i} ∈ C.𝒯 3) (y) : ‖C.θ 3 y i‖ ≤ finset_product_norm_ratio C y * ‖C.θ 3 y‖ := by
  have := Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖) (fun T _ => by positivity) h
  rw [Finset.prod_singleton] at this
  rcases (norm_nonneg (C.θ 3 y)).eq_or_lt with e | e
  · exact (norm_le_pi_norm _ i).trans_eq (by rw [← e, mul_zero])
  · exact (div_le_iff₀ e).1 this
include property_N cn block_embed g

theorem up (quarter_min : matrix_entrywise_analytic_complex_structure_analytic_matrices.vanishing_implies_zero_property) (p1 : Z.polynomial_growth_in_theta) (nm : uniform_filtration_lift_structure F S) (wronskian_growth_bound : automorphic_form_factorization F) (cN : galois_descent_framework F) (nu : frame_determinant_bounded F S) : ultrafilter_limit_structure_probabilistic_independence_bounds_3 (iterate_99 F) S := fun D R b s l y hy => by
  obtain ⟨γ, i, a, action_preserves_C, q⟩ := wronskian_growth_bound.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a action_preserves_C
  obtain ⟨r1, ⟨k, matrix_right_inverse, -, kappa_injective, theta_specialization, -⟩, one, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, q_nonneg g s 0⟩
  have u : coordinate_norm_bounds (F^[2] R) (S.C D) := nu.at g s 0 2
  generalize S.C D = C at *
  have hb := (C.base 3 three_pos dvd_rfl).1
  have : sc_reaches_class (sc_from_growth g s.1) k 1 := ⟨matrix_right_inverse⟩
  have : sc_reaches_class (sc_from_growth g s.1) (C.r 3) 1 := ⟨r1⟩
  refine ⟨γ, i, a, weight_space_monotone action_preserves_C (iterate_bound_by_threshold g l), q, (Z.ultraproduct_germs_and_hyperfilter.H_invariance_under_gamma hb hy i).ge.trans ?_⟩
  generalize multiplicative_action_instance γ y = y at q ⊢
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨E, hE⟩ := p1 D _ _ _ k hb theta_specialization 1
  have one_le_y_x := (n.ht x hx t t0 _ tr).1
  have p := @tower_positive_diophantine_approximation_and_covering (F^[2] R) _ _ y
  have key : ∀ T ∈ C.𝒯 3, ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖ ≤ (F^[12] R : ℕ) * Real.exp (-‖t‖) * filter_add_step (F^[7] R) t := fun T hT => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one T hT)
    obtain ⟨Θ, d, extract_witness_from_existential_bounded_field_degree_framework, e⟩ := single_element_monomial property_N cn block_embed n (q_nonneg g s 2) (q_nonneg g s 6) hx (theta_specialization i) fun y v =>
      (norm_le_pi_norm _ i).trans ((u y v.1).1.trans (tower_bounded_by_base_diophantine_approximation_and_covering v.2 (q_nonneg g s 9)))
    have w : ((F^[9] R : ℕ) : ℝ) * (F^[6] R : ℕ) ^ k ≤ (F^[12] R : ℕ) := by exact_mod_cast q_nonneg g s 12
    have z := quarter_min D k _ kappa_injective (show matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D k (C.θ 3 · i) from ⟨E ^ 2, fun y v => by
      obtain ⟨γ, -, a⟩ := hE y v
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (coefficient_norm_bound_coefficient_exponential_growth_bounds hT y) 2
      have a0 : 0 ≤ inner_product_of_Z_up D y := norm_nonneg _
      have a2 := pow_nonneg a0 k
      have a3 : 0 ≤ finset_product_norm_ratio C y := Finset.sum_nonneg fun _ _ => by positivity
      have a_le_t_minus_invR_times_J_with_Q : 0 ≤ ‖C.θ 3 y‖ ^ 2 * inner_product_of_Z_up D y ^ k := by positivity
      refine (mul_le_mul_of_nonneg_right a1 a2).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) a 2))
      rw [mul_pow, mul_assoc, mul_pow, pow_one]
      have ackermann_bound_by_A := le_mul_of_one_le_left (add_nonneg zero_le_one a_le_t_minus_invR_times_J_with_Q) (le_add_of_nonneg_right (norm_nonneg (multiplicative_action_instance γ y)) : (1 : ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_left (((le_add_of_nonneg_left zero_le_one).trans ackermann_bound_by_A).trans
        (le_self_pow₀ ((le_add_of_nonneg_right a_le_t_minus_invR_times_J_with_Q).trans ackermann_bound_by_A) two_ne_zero)) (sq_nonneg _)⟩)
    have m := scaled_exponential_in_closed_ball (b := F^[2] R) im
    have r : (1 : ℝ) < 1 + 1 / (F^[2] R : ℕ) := lt_add_of_pos_right _ (one_div_pos.2 (Nat.cast_pos.2 (q_nonneg g s 2 : 1 ≤ _)))
    have A := exponential_lower_bound_via_sup t0 ((extract_witness_from_existential_bounded_field_degree_framework _ m).1.trans w) fun j => by
      have v : ‖zeta_first_n_coords (fun j => I * t j) j‖ ≤ Real.exp (-t j) := (norm_of_scaled_exponential _ j).trans_le (Real.exp_le_exp.2 (by
        rw [I_mul_im, ofReal_re]; nlinarith [t0 j, Real.pi_gt_three]))
      have z0 := (extract_witness_from_existential_bounded_field_degree_framework _ (direct_sum_decomposition.product_update_split m j (mem_closedBall_self (zero_le_one.trans r.le)))).2 z ⟨j, update_self ..⟩
      have := dist_le_div_mul_dist_of_mapsTo_ball ((direct_sum_decomposition.rescaled_function d m j).mono ball_subset_closedBall) (R₂ := (F^[12] R : ℕ)) (fun w' v' => by
        beta_reduce; rw [z0, mem_closedBall_zero_iff]; exact (extract_witness_from_existential_bounded_field_degree_framework _ (direct_sum_decomposition.product_update_split m j (ball_subset_closedBall v'))).1.trans w)
        (mem_ball_zero_iff.2 ((v.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))).trans_lt r))
      beta_reduce at this
      rw [z0, update_eq_self, dist_zero_right, dist_zero_right] at this
      exact this.trans (mul_le_mul (div_le_self (Nat.cast_nonneg _) r.le) v (norm_nonneg _) (Nat.cast_nonneg _))
    have B := (pow_le_pow_left₀ (norm_nonneg _) ((eval2_hom_from_subring n hx im).1.trans (tower_monotone_in_norm (norm_I_mul_real_le_norm t))) k).trans (tower_pow_le_tower (q_nonneg g s 4))
    rw [Finset.prod_singleton, div_eq_mul_inv, e _ _ im tr, mul_assoc]
    exact mul_le_mul A ((mul_le_mul B (((one_div _).ge.trans (div_le_of_le_mul₀ (norm_nonneg _) p.le (u y tr.1).2)).trans
      (tower_nested_bound (one_le_y_x.trans (tower_lower_bound_linear (q_nonneg g s 2))) (q_nonneg g s 6))) (by positivity) tower_positive_diophantine_approximation_and_covering.le).trans (tower_mul_le_tower (q_nonneg g s 7))) (by positivity) (by positivity)
  have c : (C.𝒯 3).card ≤ 2 ^ C.r 3 := (Finset.card_le_univ _).trans_eq (by simp)
  have bound_iterated : ((2 * F^[2] R : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((q_nonneg g s 3).trans (iterate_bound_by_threshold g l))
  have index_three : (0 : ℝ) < b := Nat.cast_pos.2 ((q_nonneg g s 0 : 1 ≤ _).trans (iterate_bound_by_threshold g l))
  have v : ‖y‖ / b ≤ (1 + ‖t‖) / 2 := by
    rw [div_le_iff₀ index_three]
    push_cast at bound_iterated
    nlinarith [norm_nonneg t]
  calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ key
    _ ≤ (2 ^ C.r 3 : ℕ) * ((F^[12] R : ℕ) * Real.exp (-‖t‖) * (((2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp ((1 + ‖t‖) / 2))) := by
      have := @tower_positive_diophantine_approximation_and_covering (F^[7] R) _ _ t
      rw [nsmul_eq_mul]
      exact mul_le_mul (Nat.cast_le.2 c) (mul_le_mul_of_nonneg_left (sharper_bound (q_nonneg g s 7)) (by positivity)) (by positivity) (by positivity)
    _ = (2 ^ C.r 3 * F^[12] R * (2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp 1 * Real.exp (-((1 + ‖t‖) / 2)) := by
      rw [mul_assoc _ (Real.exp 1), ← Real.exp_add, show 1 + -((1 + ‖t‖) / 2) = -‖t‖ + (1 + ‖t‖) / 2 by ring, Real.exp_add,
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg _)).trans
      (by norm_cast; exact (q_nonneg g s 15).trans (iterate_bound_by_threshold g l))) (Real.exp_le_exp.2 (neg_le_neg v)) (by positivity) index_three.le

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.linear_dependence_coefficient_bound
