import Proofs.iterated_power_inequalities
import Proofs.approximation_valuation_bounds
import Proofs.bounded_commuting_symplectic
import Proofs.growth_bound_estimates_2
import Proofs.lie_algebra_coefficient_bound
import Proofs.lie_algebra_entry_bound

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain matrix_quadratic_form_bounds.gaussian_sum_period_domain.T IntermediateField
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable {g m N : ℕ} {τ τ' : triplet_structure g} {V : Fin m → matrix_over g ℤ}
theorem matrix_entry_polynomial_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {c : ℝ} (hc : 0 < c) (seq_E6_toM : g ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (nat_matrix_to_real : c⁻¹ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ C ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ (τ : triplet_structure g) (A : matrix_over g ℤ) (N : ℕ), hermite_reduction_conditions c τ → omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → transformed_trace_formula A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', β, hc', existence_bound_nat_param⟩ := transform_inverse_bound_unconditional g c hc normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound seq_E6_toM nat_matrix_to_real
  obtain ⟨C, β', iterated_ack_right_bound⟩ := matrix_entry_bound_instance_matrix_quadratic_form_bounds (fin_g_coproduct g) c' hc' _ (approximation_growth_bounds.growth_param_conditions.E f_preserves_bound 2) (approximation_growth_bounds.up (approximation_growth_bounds.card_sigma_le_bound f_preserves_bound seq_E6_toM)) β
  refine ⟨⌈C⌉₊, fast_growing_bounds_algebraic.approximation_valuation_bounds.single_finsupp_probabilistic_independence_bounds f_preserves_bound ((Nat.ceil_le.2 β').trans_eq (approximation_growth_bounds.E_add_cancel 5 2 normalized_valuation_ratio_diophantine_approximation_and_valuation)), fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, delta_x_expansion_sum, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ r.1
  replace delta_x_expansion_sum : _ = _ := delta_x_expansion_sum
  have real_part_of_2i_mu : int_matrix_to_real_matrix_quadratic_form_bounds (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have pair_element := J_squared (Fin g) ℝ
  have ad : ∀ A : matrix_over g ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J _ ℝ) := fun A => by
    rw [← real_part_of_2i_mu, show (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = int_matrix_to_real_matrix_quadratic_form_bounds Aᵀ from rfl, ← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds]
    exact Matrix.map_neg _ (by simp) _
  have matrix_right_inverse : ∀ A : matrix_over g ℤ, omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → omega_is_good (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ centralizer_submodule_lie_lattice_entry_bounds τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [toR_jacobian_eq, transpose_mul, transpose_mul] at this
    change _ = _
    rw [toR_jacobian_eq, ad]
    have h_exponential_bound : J (Fin g) ℝ * (cast_to_complex τ)ᵀ + cast_to_complex τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (cast_to_complex τ)ᵀ * pair_element + pair_element * cast_to_complex τ * J (Fin g) ℝ -
        J (Fin g) ℝ * delta_x_expansion_sum * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * delta_x_expansion_sum - h_exponential_bound * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have matrix_left_inverse : ∀ A : matrix_over g ℤ, omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → (neg_j_times_tau τ)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * neg_j_times_tau τ = int_matrix_to_real_matrix_quadratic_form_bounds (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := matrix_right_inverse A h
    rw [toR_jacobian_eq] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (int_matrix_to_real_matrix_quadratic_form_bounds (-_)) delta_eq_difference.det_pos.ne'.isUnit, neg_j_times_tau, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -pair_element * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J (Fin g) ℝ * cast_to_complex τ
  refine (iterated_ack_right_bound _ _ (N + 1) {A | omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ ∧ transformed_trace_formula A ≤ N} (existence_bound_nat_param τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨matrix_right_inverse A a1, le_of_eq_of_le ?_ a2⟩, (matrix_left_inverse A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, matrix_left_inverse A hA.1, ← determinant_mul_lie_lattice_entry_bounds, ← toR_jacobian_eq, T.toR_preserves_trace, int_to_rat_trace_commutes, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [transformed_trace_formula, transformed_trace_formula, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem exponential_bound_for_commuting_matrix_span {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (base : matrix_quadratic_form_bounds.divisibility_base_property) (existence_bound_lie_auxiliary : lie_algebra_growth_bound_property) {c : ℝ} (hc : 0 < c) (seq_E6_toM : g ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (nat_matrix_to_real : c⁻¹ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ κ ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ (τ : triplet_structure g) m (V : Fin m → matrix_over g ℤ) (N : ℕ), hermite_reduction_conditions c τ →
    (∀ k, omega_is_good (V k) ∈ centralizer_submodule_lie_lattice_entry_bounds τ ∧ transformed_trace_formula (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    cast_to_complex τ ∈ Submodule.span ℝ (Set.range fun k => int_matrix_to_real_matrix_quadratic_form_bounds (V k)) → ∃ N', bound_predicate τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, h_beta_le_iterate, en⟩ := matrix_entry_polynomial_bound f_preserves_bound hc seq_E6_toM nat_matrix_to_real
  obtain ⟨b, beta_plus_one_le_iter, Z⟩ := bilinear_form_shift_operator.Z.submodule_operations_diophantine_bound_matrix_diophantine_approximation bilinear_form_shift_operator.height_one_real (fin_g_coproduct g) _ (approximation_growth_bounds.growth_param_conditions.E f_preserves_bound 1) (approximation_growth_bounds.card_sigma_le_bound f_preserves_bound seq_E6_toM)
  replace beta_plus_one_le_iter := fast_growing_bounds_algebraic.approximation_valuation_bounds.single_finsupp_probabilistic_independence_bounds f_preserves_bound (beta_plus_one_le_iter.trans_eq (approximation_growth_bounds.E_add_cancel 2 1 normalized_valuation_ratio_diophantine_approximation_and_valuation))
  obtain ⟨κ, eval_rename_sum_exists, H⟩ := existence_bound_lie_auxiliary g c hc normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound seq_E6_toM nat_matrix_to_real
  replace eval_rename_sum_exists := fast_growing_bounds_algebraic.approximation_valuation_bounds.single_finsupp_probabilistic_independence_bounds f_preserves_bound eval_rename_sum_exists
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun τ m V N r h1 h2 h3 => ?_⟩
  clear h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (gl_secondary_theorem g).2.1
  have ad : good_sequence_properties (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (real_span_inf gl_secondary_theorem _ _).ge ⟨a2, (s2 _).2 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ r.1).2.1⟩⟩
  have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
  have c0_prime_bound : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans c0_prime_bound
  have t2 : bilinear_form_shift_operator.choice_admissibility (approx_star 𝔰) ((N + 2) ^ b) := by
    convert (Z N triangular_action_conditions).2.1 _ (period_domain_gaussian_sum_triple_product period_domain_axiom_holds_matrix_quadratic_form_bounds base (D1_lt_d period_domain_axiom_holds_matrix_quadratic_form_bounds) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * omega_is_good _ + omega_is_good _ * A = 0
    rw [← zero_sub, int_to_rat_sub, T.intEmbed_symplectic_form, show omega_is_good (0 : matrix_over g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, anti_commutes_with_J]
  obtain ⟨N', bound_iterated, k_leq_R_bound⟩ := (H _ τ ((maximal_lie_algebra_slice_properties_hold g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((poly_eval_comp C 1 c0_prime_bound).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, bound_iterated⟩,
    k_leq_R_bound.trans (T.up c0_prime_bound (by positivity) (T.up c0_prime_bound (by positivity) le_rfl b) κ)⟩
theorem base_case_degree_property_conclusion (base : matrix_quadratic_form_bounds.divisibility_base_property) (g1 : self_referential_minimal_divisor) (existence_bound_lie_auxiliary : lie_algebra_growth_bound_property) : fast_growing_bounds_algebraic.approximation_valuation_bounds.bounded_degree_property_approximation_valuation_bounds_2 := fun g M c₁ h_mu_property ht => by
  have f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions c₁ := h_mu_property.tower_one_lower_bound
  have hM := h_mu_property.to_nat_primrec
  have seq_E6_toM := h_mu_property.g_le_b
  have hc : (0 : ℝ) < 1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g := one_div_pos.2 (by exact_mod_cast matrix_quadratic_form_bounds.N.positivity_siegel_theta_bound_2 g)
  have nat_matrix_to_real : (1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g : ℝ)⁻¹ ≤ c₁ := by rw [one_div, inv_inv]; exact_mod_cast h_mu_property.red.2.2
  have gamma_existence_2 : ∀ σ ∈ symm_implies g, ∃ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, hermite_reduction_conditions (1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 σ) := fun σ h => (h_mu_property.red.1 σ h).imp fun _ => h_mu_property.red.2.1 _
  have b := h_mu_property.base
  generalize (1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g : ℝ) = c at hc nat_matrix_to_real gamma_existence_2 b
  obtain ⟨M₂, double_poly_map, g1⟩ := g1 g
  obtain ⟨C, h_beta_le_iterate, en⟩ := matrix_entry_polynomial_bound f_preserves_bound hc seq_E6_toM nat_matrix_to_real
  obtain ⟨κ, beta_plus_one_le_iter, cs⟩ := exponential_bound_for_commuting_matrix_span f_preserves_bound base existence_bound_lie_auxiliary hc seq_E6_toM nat_matrix_to_real
  obtain ⟨C', eval_rename_sum_exists, opaque_implication_3⟩ := conclusion_lie_lattice_entry_bounds_3 helper_lemma (period_domain_gaussian_sum_triple_product period_domain_axiom_holds_matrix_quadratic_form_bounds base (D1_lt_d period_domain_axiom_holds_matrix_quadratic_form_bounds)) (bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque) g M c _ b hM c₁ f_preserves_bound h_mu_property.le.1 h_mu_property.le.2
  replace eval_rename_sum_exists := fast_growing_bounds_algebraic.approximation_valuation_bounds.single_finsupp_probabilistic_independence_bounds f_preserves_bound eval_rename_sum_exists
  have gamma_in_level3_implies : IsIntegral ℚ _ := ((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top
  have h_a_le_t : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ fast_growing_bounds_algebraic.A 3 c₁ := by
    have := h_mu_property.le.1
    rw [adjoin.finrank gamma_in_level3_implies, ← Polynomial.cyclotomic_eq_minpoly_rat (primitive_root_exp_one_over_8M2 hM) (by positivity), Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_le _).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  have k_le_bound : c₁ ≤ c₁ := le_rfl
  have h_scaling_bound : (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ ≤ fast_growing_bounds_algebraic.A 30 c₁ := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  have h_finrank_bound_7 : ∀ N, Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * (C' * ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4) ≤ (N + 2) ^ fast_growing_bounds_algebraic.A 30 c₁ :=
    fun N => by repeat' first | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.x_le_pow_A_j_R f_preserves_bound | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.semiconj_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.mod_p_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.pos_sqrt_matrix f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound
  clear h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists h_a_le_t k_le_bound seq_E6_toM nat_matrix_to_real
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨_, le_rfl, fun τ N ⟨hτ, U, hU, hs⟩ => ?_⟩
  generalize fast_growing_bounds_algebraic.A 30 c₁ = ω at h_scaling_bound h_finrank_bound_7
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : bounded_commuting_family N τ V := ⟨hτ, fun k => ⟨show _ = _ from toR_jacobian_eq (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [toR_jacobian_eq]
      exact (determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds (hA k).symm).trans (determinant_mul_lie_lattice_entry_bounds _ _))) _ hs).eq⟩
  have orbit_embedding : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.floor_log_theta_inverse_over_f (ι := Fin m × fin_g_coproduct g × fin_g_coproduct g) (C * (N + 1))
    (fun d (σ : triplet_structure g) => bounded_commuting_family N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.relation_B_unique hp
  obtain ⟨k₁, matrix_right_inverse, matrix_left_inverse⟩ := opaque_implication_3 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ double_poly_map dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := gamma_existence_2 τ' mk.tgt
    obtain ⟨u', -, inv_apply_2⟩ := (torus_fourier_theta_series.automorphism_inverse_symplectic_torus_fourier_theta_series period_domain_axiom_holds_matrix_quadratic_form_bounds g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.transpose_2 mk.tgt inv_apply_2 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.opaque_ext_implies_bound (torus_fourier_theta_series.automorphism_inverse_symplectic_torus_fourier_theta_series period_domain_axiom_holds_matrix_quadratic_form_bounds) mk
    obtain ⟨V'', p''⟩ := p'.transpose_2 r.1 (fun n _ => (gamma_symplectic_properties γ n).1) (fun n _ => ⟨1, (gamma_symplectic_properties γ n).2.1⟩) fun φ h =>
      ⟨_, matrix_conjugate γ mk.tgt h, fun n _ => (gamma_symplectic_properties γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := gamma_existence_2 τ hτ
  obtain ⟨N', n1, shift_two⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨matrix_conjugate γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [norm_via_symplectic_trace, norm_via_symplectic_trace, int_equality_from_all_zmod fun n _ => trace_congruence_modular (gamma_symplectic_properties γ n).2.1 (gamma_symplectic_properties γ n).1 ((gamma_symplectic_properties γ n).2.2 _) ((gamma_symplectic_properties γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.approx_mul_inv γ * V l - V l * T.approx_mul_inv γ * V k + orbit_embedding k l) * γ⁻¹.1) (by
      rw [T.equivariance_of_embedding helper_lemma γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (determinant_mul_lie_lattice_entry_bounds _ _).trans (congrArg (· * _) (determinant_mul_lie_lattice_entry_bounds _ _))⟩)
  replace n1 := (analytic_zeta_polynomial_dependence_result helper_lemma symplectic_group_preserves_slices g γ⁻¹ _).1 _ n1
  obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := helper_lemma g
  rw [l1, l1, ← ((choice_cp_log_q_bound _ (choice_q_H_pi_bound γ).1).2 τ hτ).2.2 _ (choice_q_H_pi_bound γ⁻¹).1, ← T.int_to_rat_mul, T.approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2, (m_divisible_by_three τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, c0_prime_bound, -⟩ := ht τ k₁ N' matrix_right_inverse n1
  · have sc : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
    refine ⟨k₁, matrix_right_inverse, matrix_left_inverse.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sc)).trans (h_finrank_bound_7 N)), by positivity, s, s0,
      fun i => ⟨(hs i).1, W.matrix_determinant_and_nullspace.mono (hs i).2 ?_⟩⟩
    have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
    have c0_prime_bound : (2 : ℝ) ≤ N + 2 := by linarith
    have theta_log_map : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine (T.up c0_prime_bound (by positivity) (le_trans ?_ (poly_eval_comp _ _ c0_prime_bound)) _).trans (pow_le_pow_right₀ (by linarith) h_scaling_bound)
    have one_le_y_x : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      rw [pow_mul]
      exact le_trans (by exact_mod_cast sc) (pow_le_pow_left₀ (by positivity) (poly_eval_comp (2 * C + 1) 1 c0_prime_bound) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 matrix_left_inverse) y2 theta_log_map (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left one_le_y_x C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel orbit_embedding hs
    have le := c0_prime_bound.trans (((gl_secondary_theorem g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
theorem divisibility_property_for_object (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ matrix_quadratic_form_bounds.number_theoretic_transfer.covering_set_property T) (good : approximation_growth_bounds.base_data_existence_prop) (modular_form_norm_estimates : approximation_growth_bounds.combined_conditions_hold_approximation_growth_bounds) (eqn : approximation_growth_bounds.main_estimate_from_conditions) (ht : approximation_growth_bounds.large_radius_conclusion) :
    fast_growing_bounds_algebraic.approximation_valuation_bounds.divisibility_property_approximation_valuation_bounds_2 := fun g M hM hd => by
  have h_mu_property := good g M hM hd
  obtain ⟨e1, -⟩ := modular_form_norm_estimates g M _ h_mu_property
  have lv : matrix_quadratic_form_bounds.number_theoretic_transfer.OpSubgroupStructure g M := ⟨dvd_trans ⟨4, rfl⟩ h_mu_property.dvd, ⟨_, h_mu_property.compatible_structure_canonical_family, hq g M hM⟩, h_mu_property.p_adic_main_theorem, _, e1⟩
  have h := ht g M _ lv ⟨h_mu_property.mono (approximation_growth_bounds.E_geq_R_monotone_lower_bound 30 _), e1, (eqn g M _ h_mu_property lv).mono (approximation_growth_bounds.up le_rfl)⟩
  rw [approximation_growth_bounds.E_add_cancel, approximation_growth_bounds.E_add_cancel] at h
  exact ⟨h_mu_property.mono (approximation_growth_bounds.up le_rfl), h⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix Complex
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix toR anti_commutes_with_J period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma neg_j_times_tau rational_theta_series)
open W (over_morphism_component_properties integrality_conditions_main symplectic_structure p_adic_norm_formula irreducibility_and_nonzero)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (grw transformed_data_structure trace_via_single_entries hom_composition_action indicator_nnreal_module_map_teichmuller)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (gamma_decomposition_galois_analytic_approximation)
open R (continuous_linear_map_pi_proj rho_linear_map_apply)
open H (property_N local_index_type G normalized_ratio_power exp_quadratic_approx weight_positive_phragmen_lindelof_decay weight_at_most_one)
open N (is_fixed_point_condition)
open descent_approximation_framework.filtered_ring_approximation (equivariant_function_characterization_filtered_ring_approximation gamma_in_level3_implies_L_property)
open scoped N.special_point_condition
theorem reduction_growth_bound_conclusion (red : self_referential_property) (sg : def_finite_stratification) (up : group_action_theta_compatibility) : fast_growing_bounds_algebraic.approximation_valuation_bounds.growth_bound_property_approximation_valuation_bounds_2 := fun g M 𝒯 L₀ D r τ B q p b 𝒥 s h coefficient_true_branch Γ Y k f L hf => by
  have M0 := L₀.1
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := existence_of_compatible_subgroup up s h one_pos
  obtain ⟨R, -, hR⟩ := bounded_coset_covering (intersection_subgroup_product_bound L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using p_adic_lift_bound h coefficient_true_branch L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.tag_of 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (transformed_data_structure property_N (gamma_in_level3_implies_L_property z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, kappa_injective⟩ := unit_and_element_exist_for_X L₀
  obtain ⟨C₀, c1, e⟩ := coefficient_true_branch.p_adic_norm_formula
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, eta2_over_eta3_cubed⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ eta2_over_eta3_cubed
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, D4_vec_mul_injective⟩ := u _ d3.2
  have matrix_right_inverse := (s2 (transformed_data_structure property_N (gamma_in_level3_implies_L_property d2) a) (multiplicative_action_instance δ (multiplicative_action_instance γ y)) ⟨t, t0, multiplicative_action_instance δ x, Set.mem_image_of_mem _ a2, (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.transformed_identity_analytic_inverse_branch property_N (gamma_in_level3_implies_L_property d2) a _).symm.subst
    (motive := fun Z => D.structure_morphism_data Z _ _) (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.transformed_positivity_and_relation property_N (gamma_in_level3_implies_L_property d2) a _ (a.annihilator_is_zero.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have matrix_left_inverse := (kappa_injective _ (element_in_adjoin_from_subring_condition ε' (linear_poly_eval h m))).1 _ (s1 (transformed_data_structure property_N (gamma_in_level3_implies_L_property d2) a))
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, descent_approximation_framework.filtered_ring_approximation.equivariant_value_invariance H.small_nats_distinct_mod_p_private (L.1 d3.1) m ((equivariant_function_characterization_filtered_ring_approximation.1 hf).2 _ d3.1 _ m), D4_vec_mul_injective y m, H.norm_sq_of_G_eq_j_times_v] at matrix_right_inverse
  rw [norm_power_invariance L₀ _ (linear_poly_eval h m)] at matrix_left_inverse
  generalize exists_renaming_subgroup (matrix_quadratic_form_bounds.multiplicative_action_instance ε'.1 (τ y)) (S (transformed_data_structure property_N (gamma_in_level3_implies_L_property d2) a)) = w at matrix_right_inverse matrix_left_inverse
  haveI : Nonempty (matrix_quadratic_form_bounds.separating_model_data g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have g_at_base := weight_positive_phragmen_lindelof_decay m
  have n0 := (linear_poly_eval h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (pow_step (rational_theta_series M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos g_at_base (p * k))
  calc _ = ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ (p * k) * (nonunit_iff_valuation_lt_one M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ (p * k) * w ^ (b * k) * (nonunit_iff_valuation_lt_one M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (nonunit_iff_valuation_lt_one M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right matrix_right_inverse (by rw [nonunit_iff_valuation_lt_one]; positivity)
    _ = |C'| * ‖rational_theta_series M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [nonunit_iff_valuation_lt_one]; ring
    _ = _ := by rw [← e y (X_in_W_level_set m)]; ring
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
