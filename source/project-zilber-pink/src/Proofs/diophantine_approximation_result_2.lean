import Proofs.diophantine_lift_statement
import Proofs.valuation_predicate_transfer
import Proofs.schmidt_subspace_theorem_3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.R.C
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.U matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal filter_add_step)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (scaling_factor_existence ht p_adic_condition inner_derivation_mod flat_instance_indexed_norm_entropy_fiber schmidt_subspace_bound_height_bounds_and_theta_series_approximation)
open scoped IntermediateField
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {ζ : ℂ}
theorem main_parametric_subspace_theorem {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (h_mul_le_9 : valuation_subring_bound_transcendence_valuation_bounds) (hST : equivariance_valuation_approximation) (h_val_galois_bound : matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois) (w_reduction_descent : matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system) (hW : flat_instance_indexed_norm_entropy_fiber) (h_good_element : schmidt_subspace_bound_height_bounds_and_theta_series_approximation) (matrix_conjugate : h_field_automorphism_extension) (field_automorphism_transfer_instance : field_automorphism_transfer)
    (aut : matrix_quadratic_form_bounds.F.structural_axioms) (cast_to_complex : commutation_preservation) (eval_shift_hom : commutativity_under_transfer C) (z : is_admissible_algebraic_number C ζ) (m₀ m c₁ n : ℕ) (index_three : m₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (bound_iterated : m ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (k_leq_R_bound : c₁ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (card_le_two_pow_T : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (h_lv_zero : ∃ c ≤ fast_growing_bounds_algebraic.A 260 normalized_valuation_ratio_diophantine_approximation_and_valuation, diophantine_approximation_bounds_7.R.lift_combined_hypothesis_mn_diophantine_approximation_lift C ζ m n c) (submatrix_2 : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.H.apply_to_D C ζ m₀ c) : ∃ c ≤ fast_growing_bounds_algebraic.A 261 normalized_valuation_ratio_diophantine_approximation_and_valuation,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : index_data_structure C m) x (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : transcendental_witness), quaternion_structure I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z →
    unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N₀ v → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, integer_matrix_properties f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    prime_set_valuation_condition I ζ m₀ c₁ P x y 𝒬 → choice_admissibility D (x false) (X ^ c) ∨ p_adic_condition k 𝒬 (ht y / X + X ^ c) := by
  classical
  obtain ⟨c2, pm_identity, h_lv_zero⟩ := h_lv_zero
  obtain ⟨abs_le_one_cases, ev_negation_identity, hH⟩ := approximation_degree_at_most_three field_automorphism_transfer_instance aut D C ζ z m n
  obtain ⟨linear_bound_coefficient, field_extension_rational_function_closure, h_mul_le_9⟩ := fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (h_mul_le_9 n normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound card_le_two_pow_T)
  obtain ⟨main_result_final, pointwise_has_witness, submatrix_2⟩ := submatrix_2
  obtain ⟨main_classification_result, h_mono_bound_4, h7⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow main_result_final)).pow c₁).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow main_result_final)).add
    ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const m).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const m₀).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow main_result_final))))
  obtain ⟨c, q, hc⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 261) (fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (auxiliary_bound_existence n c2 (abs_le_one_cases + 1) 3 linear_bound_coefficient main_classification_result (fast_growing_bounds_algebraic.A 260 normalized_valuation_ratio_diophantine_approximation_and_valuation) (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer card_le_two_pow_T) pm_identity (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega))
    (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) (fast_growing_bounds_algebraic.gl_scaling_invariance.up field_extension_rational_function_closure) (by
      subst h_mono_bound_4
      exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 hd one_point_weighted_sum_probabilistic_independence_bounds block_sign_matrix hpr compose_polynomial_with_arg rel hQ => ?_⟩
  clear q pm_identity ev_negation_identity field_extension_rational_function_closure pointwise_has_witness h_mono_bound_4 index_three bound_iterated k_leq_R_bound card_le_two_pow_T
  have span_of_pair := hd.two
  have norm_inv_two_complex_le_one : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X span_of_pair 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_lv_zero L I x _ X Z T ξ ev N U N₀ v (vanishing_set_function_family n c2 X) hd (norm_inv_two_complex_le_one.trans one_point_weighted_sum_probabilistic_independence_bounds) block_sign_matrix hpr with h | ⟨J, sc_reaches_class, left_kernel_of_one_minus_eps, matrix_j_def, h_class_reach, h_sc_reaches, hl⟩
  · exact .inl (bound_monotonicity_diophantine_approximation_valuation_3 h (by exact_mod_cast norm_inv_two_complex_le_one))
  right
  have standard_etale_charts : X ≤ threshold_bound_height_bound_thue_siegel n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, x0_2, box_nat, lam_eq, ⟨Λ⟩⟩ := submatrix_2 (threshold_bound_height_bound_thue_siegel n c2 X) sc_reaches_class (span_of_pair.trans standard_etale_charts) h_class_reach
    (h_sc_reaches.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (span_of_pair.trans standard_etale_charts)
  replace hc := fun N => hc X span_of_pair _ N le_rfl
  beta_reduce at h7
  generalize threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_final = Y at box_nat Λ h7
  generalize threshold_bound_height_bound_thue_siegel n c2 X ^ main_classification_result = b at h7 hc
  obtain ⟨w, hw, G, eval2_vanishing_specialized, O, hd', ok, hto, sep, matrix_compatibility_under_map, hex, hB⟩ := hl m₀ l Y Λ lp lam_eq (by omega)
  obtain ⟨M, M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  obtain ⟨v', hM⟩ := hM w (membership_transitivity C cast_to_complex (fun σ u m => eval_shift_hom σ _ u U N₀ v m block_sign_matrix hpr) hw)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ threshold_bound_height_bound_thue_siegel n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z eval2_vanishing_specialized N m₀ l Y Λ G hd'.mod span_of_pair ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have triangular_action_conditions : 0 < Module.finrank (kernel_sub T) (G.K T ξ) := Module.finrank_pos
  have vanishing_propagation : 0 < (X + b) ^ (abs_le_one_cases + 1) := pow_pos (by omega) _
  have ax_schining_main : X + b ≤ (X + b) ^ (abs_le_one_cases + 1) := Nat.le_self_pow (by omega) _
  have matrix_determinant_diophantine_approximation : (X + Y) ^ abs_le_one_cases ≤ (X + b) ^ (abs_le_one_cases + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (kernel_sub T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have block_extract_lower_right := IntermediateField.subset_adjoin (kernel_sub T) (E := L)
  obtain ⟨ψ, combined_map_first_component, hψ, h_combined_map⟩ := h_mul_le_9 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (abs_le_one_cases + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (block_extract_lower_right _ ⟨.inl i, rfl⟩), (un _ Y _).1 (block_extract_lower_right _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (block_extract_lower_right _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (block_extract_lower_right _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (block_extract_lower_right _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (block_extract_lower_right _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono matrix_determinant_diophantine_approximation (pow_le_pow_right₀ one_le_two matrix_determinant_diophantine_approximation)) left_kernel_of_one_minus_eps matrix_j_def sep matrix_compatibility_under_map sat (product_power_inequality_height_bound_thue_siegel triangular_action_conditions vanishing_propagation hBc)
  clear hc ax_schining_main matrix_determinant_diophantine_approximation
  have total_coeff_degree : degree_2 T (ψ : L) ≤ Module.finrank (kernel_sub T) (G.K T ξ) := norm_le_total_norm _ ψ
  generalize Module.finrank (kernel_sub T) (G.K T ξ) = N₁ at hF triangular_action_conditions hψ h_combined_map total_coeff_degree
  generalize (X + b) ^ (abs_le_one_cases + 1) = W at hF vanishing_propagation hψ h_combined_map
  have def_adjoint_commutator : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : N₁ * W * cubic_polynomial_derivation_existence_localization n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubic_polynomial_derivation_existence_localization; ring
  rw [def_adjoint_commutator] at hψ
  change lattice_reindexing_linear_maps T (ψ : L) _ (2 ^ lift_to_zmod_p_pow n linear_bound_coefficient X W N₁) at hψ
  rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds] at h_combined_map
  unfold main_upper_bound_expression at hF
  have zero_pos_def : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_combined_map zero_pos_def
  generalize lift_to_zmod_p_pow n linear_bound_coefficient X W N₁ = E at hF hψ
  have x0 : val eval2_vanishing_specialized (ψ : L) ≠ 0 := fun e => combined_map_first_component (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval2_vanishing_specialized ψ D E N₁ Z hd'.mod.indep hψ total_coeff_degree (by omega) (by omega) e))
  have germ_valuation_axioms : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w_reduction_descent m _ L _ X Z T ξ eval2_vanishing_specialized N ψ D _ hd'.mod germ_valuation_axioms hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have x_d_pos : 0 < X * D := Nat.mul_pos (by omega) zero_pos_def
  have p0 : 0 < N * M := Nat.mul_pos hd'.mod.pos M0
  refine wt_monotone (valuation_subring_additive hW ((hW k).2.1 _ p0) (h_good_element k (Fin m) y (y I.z) (val eval2_vanishing_specialized ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le germ_valuation_axioms (one_le_pow₀ one_le_two)) (Nat.mul_pos x_d_pos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · intro h_valuation_subring_4 hp q hn
    obtain ⟨rotated_exponential, wz⟩ := hQ.1 h_valuation_subring_4 q
    have u : ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = h_valuation_subring_4.comap (algebraMap k ℂ) →
        ∀ a : ℕ, a ∣ N * M → O'.valuation (a : ℂ) = 1 := by
      rintro O' e a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (N * M : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_lt_one_comap_iff, e, valuation_lt_one_comap_iff, map_natCast] at this
    refine ⟨wz, fun O' e => ?_⟩
    have h_y_in_o_2 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ rotated_exponential i)
    have infinite_place_nat_eq_id := u O' e N (Dvd.intro _ rfl)
    obtain ⟨F, _, le, hE⟩ := secondary_main_result_valuation_gauss_sum_transcendence matrix_conjugate hd'.mod ok hto infinite_place_nat_eq_id (fun f a => rel f (a.mono compose_polynomial_with_arg (pow_le_pow_right₀ one_le_two compose_polynomial_with_arg))) _
      (hM h_valuation_subring_4 O' q hp (u h_valuation_subring_4 rfl M (Dvd.intro_left _ rfl)) e)
    refine h_val_galois_bound m n L _ X Z T ξ eval2_vanishing_specialized N I.z Q F O O' ψ _ hd'.mod hT (le (block_extract_lower_right _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 matrix_compatibility_under_map infinite_place_nat_eq_id h_y_in_o_2
      fun σ h1 h2 => h_combined_map _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
    simpa [eval_ring_hom_transcendence_valuation_bounds_3] using (over_invariant_under_field_equiv matrix_compatibility_under_map σ (MvPolynomial.X i)).1
  have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have nonvanishing_log_representation : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) choice_q_H_pi_bound
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 x_d_pos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := real_linear_bound (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    (b := (E + X * D : ℕ)) a1 a2 (Nat.cast_nonneg _) (by
      rw [Nat.cast_mul (X * D) X, mul_div_cancel₀ _ (by positivity)]; linarith)
  have cancellation_mod_three := log_le_pow_bound (a := X + b) p0 (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have existence_bound_nat_param : ((E + X * D : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have := Nat.le_mul_of_pos_left (E + X * D) (show 0 < X by omega)
    have : E + X * D + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem main_theorem_13_hypotheses (h2 : nonvanishing_or_extension_property_transcendence_valuation_bounds) (h_mul_le_9 : valuation_subring_bound_transcendence_valuation_bounds) (hST : equivariance_valuation_approximation) (h_filter_cond_2 : matrix_quadratic_form_bounds.number_theoretic_transfer.norm_torsion_bound) (h_val_galois_bound : matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois) (w_reduction_descent : matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system) (matrix_conjugate : h_field_automorphism_extension) (field_automorphism_transfer_instance : field_automorphism_transfer)
    (aut : matrix_quadratic_form_bounds.F.structural_axioms) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (hW : flat_instance_indexed_norm_entropy_fiber) (h_good_element : schmidt_subspace_bound_height_bounds_and_theta_series_approximation) (cast_to_complex : commutation_preservation) (h_lv_zero : diophantine_approximation_bounds_7.R.bounded_le_260_statement) : diophantine_approximation_bounds_7.R.bounded_le_320_statement := by
  intro D K ζ normalized_valuation_ratio_diophantine_approximation_and_valuation m₀ m c₁ cast_vec_int_to_rat eval_shift_hom index_three bound_iterated k_leq_R_bound submatrix_2
  have f_preserves_bound := cast_vec_int_to_rat.mk_derivative_from_leibniz.tower_one_lower_bound
  choose! cn hC derivation_valuation_transfer_from_hypotheses using fun n (h : n < m) => main_parametric_subspace_theorem K f_preserves_bound h_mul_le_9 hST h_val_galois_bound w_reduction_descent hW h_good_element matrix_conjugate field_automorphism_transfer_instance aut cast_to_complex eval_shift_hom cast_vec_int_to_rat.epsilon_M m₀ m c₁ n index_three bound_iterated k_leq_R_bound (h.le.trans bound_iterated)
    (h_lv_zero D K ζ normalized_valuation_ratio_diophantine_approximation_and_valuation m n cast_vec_int_to_rat bound_iterated (h.le.trans bound_iterated)) submatrix_2
  obtain ⟨c1, q_bracket_bound, hR⟩ := section_I_consequence K f_preserves_bound h_filter_cond_2 m bound_iterated (le_self_add.trans cast_vec_int_to_rat.cast_vec_int_to_rat.2.1)
  obtain ⟨C, q, spectrum_map_comp_3, hC⟩ : ∃ C ≤ fast_growing_bounds_algebraic.A 261 normalized_valuation_ratio_diophantine_approximation_and_valuation, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, fast_growing_bounds_algebraic.gl_scaling_invariance.up q_bracket_bound, hC⟩
  obtain ⟨C', q', h2⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 266) (fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (h2 m C _ (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer bound_iterated) q))
  refine ⟨C' * (C + 1), by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun I x k _ y P 𝒬 hat his hz lie_adjoint_and_bilinear_forms hQ => ?_⟩
  obtain ⟨U, N, v, block_sign_matrix, hpr⟩ := existence_of_U_N_v le_H_plus_one_times_pi (hat.2 false).1
  have h0 := ht_nonneg_height_degree_bounds_3 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) lie_adjoint_and_bilinear_forms with ⟨G, Q, germ_at_zero, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, mod, eval_homogeneous_division_equivalence⟩
  · right
    have h_main_conjunction : 0 < G.natAbs := Int.natAbs_pos.2 germ_at_zero
    refine wt_monotone ((hW k).2.1 _ h_main_conjunction) (fun O q => ?_) ?_
    · obtain ⟨rotated_exponential, wz⟩ := hQ.1 O q
      have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aeval_in_subfield O rotated_exponential Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;>
        simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using a2
    have s2 := log_le_pow_bound (a := P ^ C') h_main_conjunction (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have cancellation_mod_three : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have span_of_pair : 2 ≤ X := lie_adjoint_and_bilinear_forms.trans compose_polynomial_with_arg
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod span_of_pair (up _ spectrum_map_comp_3)
  rcases derivation_valuation_transfer_from_hypotheses n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 ⟨span_of_pair, mod, eval_homogeneous_division_equivalence, hat, r2 (is_property_preserved_under_ring_hom (algebraMap k ℂ) his compose_polynomial_with_arg)⟩
    (up _ (hC n nm)) block_sign_matrix hpr compose_polynomial_with_arg r1 hQ with h | h
  · exact .inl (bound_monotonicity_diophantine_approximation_valuation_3 h top)
  · exact .inr (wt_monotone h (fun _ h => h) (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 compose_polynomial_with_arg)) top))
theorem main_theorem_10_hypotheses (hW : flat_instance_indexed_norm_entropy_fiber) (cls : diophantine_approximation_bounds_7.R.bounded_le_320_statement) (s1 : diophantine_approximation_bounds_7.R.main_spec_uniqueness true) (s2 : diophantine_approximation_bounds_7.R.main_spec_uniqueness false) : diophantine_approximation_bounds_7.R.statement_diophantine_approximation_lift_6 := by
  intro S D ζ normalized_valuation_ratio_diophantine_approximation_and_valuation m₀ cast_vec_int_to_rat eval_shift_hom index_three submatrix_2
  have f_preserves_bound := cast_vec_int_to_rat.mk_derivative_from_leibniz.tower_one_lower_bound
  choose m c mod_p_map qc sp using fun t => (show diophantine_approximation_bounds_7.R.main_spec_uniqueness t by cases t; exacts [s2, s1]) D _ ζ cast_vec_int_to_rat.epsilon_M m₀ normalized_valuation_ratio_diophantine_approximation_and_valuation cast_vec_int_to_rat.cast_vec_int_to_rat index_three
  choose e root_of_unity_map he using fun t => fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (cast_vec_int_to_rat.up (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) eval_shift_hom (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer index_three) (mod_p_map t) (qc t) (fast_growing_bounds_algebraic.gl_scaling_invariance.p_adic_prime_nonzero submatrix_2))
  choose d weighted_matrix_sum hd using fun t => approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow (c t)).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).add
    (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow (c t)).pow 2).mul ((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow (c t)).pow 3).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).pow (e t)))
  replace weighted_matrix_sum : ∀ t, d t ≤ fast_growing_bounds_algebraic.A 340 normalized_valuation_ratio_diophantine_approximation_and_valuation := fun t => by
    rw [weighted_matrix_sum]
    have := qc t
    have := root_of_unity_map t
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := weighted_matrix_sum true
    have := weighted_matrix_sum false
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun A hA y y' k _ ξ pt hy' => or_iff_not_imp_left.2 fun subgroup_finiteness_property_base => ?_⟩
  have eta_pos := ht_nonneg_height_degree_bounds_3 ξ
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two hA 3
    nlinarith⟩
  have lie_adjoint_and_bilinear_forms : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key : ∀ t : Bool, p_adic_condition k (fun O => (diophantine_triple_conditions (S.C D) y O ↔ ¬ t) ∧ (t → inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 y)) (scaling_factor_existence ((S.C D).θ 3 y')) O ∧
      y' ∉ jet_universe_contains_special_set (D.tag_of 3) {y})) (2 * (ht ξ / P) + A ^ (4 * (d false + d true))) := fun t => by
    obtain ⟨ℱ, f1, f2, l_fixes_vector_c⟩ := sp t y y' k ξ P pt hy' lie_adjoint_and_bilinear_forms
    have hd := hd t P lie_adjoint_and_bilinear_forms
    have bad_prime_condition : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at f2 l_fixes_vector_c
    beta_reduce at hd
    generalize P ^ c t = Q at f1 f2 l_fixes_vector_c hd bad_prime_condition
    have u1 : P ≤ Q ^ 3 * P := Nat.le_mul_of_pos_left P (pow_pos bad_prime_condition 3)
    have double_submodule_via_product : Q ≤ Q ^ 3 * P := (Nat.le_self_pow (by omega) Q).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hd' : (Q : ℝ) + 1 + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have matrix_auxiliary_linear_relation_existence : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 bad_prime_condition
    have bounded_rational_combination : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ matrix_auxiliary_linear_relation_existence
    have w_is_grade_zero : (0 : ℝ) ≤ ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by positivity
    have o := (hW k).1 transcendental_witness ℱ (fun q => q) (fun _ => Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t))
      (fun O => ∃ q ∈ ℱ, q O) (fun q hq => by
        obtain ⟨I, x, k', _, η, le, rfl, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := l_fixes_vector_c q hq
        refine ((hW k).2.2.2 k' q _ Q le).2 card_le_two_pow_T (wt_monotone ((he t I x k' η _ q bound_iterated (le_two_pow_T _ double_submodule_via_product).1 k_leq_R_bound (lie_adjoint_and_bilinear_forms.trans u1)
          (le_two_pow_T _ double_submodule_via_product).2).resolve_left fun h => subgroup_finiteness_property_base (bound_monotonicity_diophantine_approximation_valuation_3 h ?_)) (fun _ h => h) (by gcongr))
        rw [pow_succ A]; nlinarith [top t, mul_le_mul_of_nonneg_right bounded_rational_combination w_is_grade_zero]) fun _ _ h => h
    refine wt_monotone (valuation_subring_additive hW o f2 fun O _ a b => ⟨a.1, a.2, fun q hq h => b ⟨q, hq, h⟩⟩) (fun _ h => h) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 f1)
      (show 0 ≤ (Q : ℝ) * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t) by positivity)
    have e1 : (Q : ℝ) * (Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t)) =
        ht ξ / P + 1 / P + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by
      generalize ((Q ^ 3 * P : ℕ) : ℝ) ^ e t = w
      push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    linarith [top t]
  have g_inverse_lipschitz : 4 * (ht ξ / P) ≤ ht ξ / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  refine wt_monotone (valuation_subring_additive hW (key false) (key true) fun O _ a b => ?_) (fun _ h => h) (by rw [pow_succ A]; nlinarith)
  have nb : ¬ diophantine_triple_conditions (S.C D) y O := fun h => b ⟨by simpa using h, by simp⟩
  exact ⟨by simpa using nb, fun _ => Or.resolve_left a nb⟩
end automorphic_transfer_framework.R.C
