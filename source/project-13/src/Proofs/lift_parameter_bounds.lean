import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)

namespace lift_approximation_transfer
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem rho_at_least_two (h : L.large_parameters_hypotheses) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_sub_ne_zero : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h_sub_ne_zero.trans hρ

private theorem epsilon_over_ten_bound (h : L.large_parameters_hypotheses) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have linear_bound_sq : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem g_over_rho_minus_one_bound (h : L.large_parameters_hypotheses) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_lam_pos : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := rho_at_least_two h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h_sub_ne_zero : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have continuity_of_L_on_real_domain : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have h_snd_bound : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.kappa_nonneg
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε]; positivity
        gcongr
end lift_approximation_transfer

open lift_approximation_transfer in
theorem main_implication_chain_result_main_estimates_and_descent_2 : implication_chain_to_sieve_bilinear_intersection_axioms_5 := by
  intro h_intro_45 h_weight_bound_4 h_approx_update bilinear_axioms A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk successor_x hD
    rep flat_case_split loc off shift_matrix_factorization card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with h_c_def_4
  have two := rho_at_least_two h
  have cpos : 0 < c := by rw [h_c_def_4]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.finite_step_range_condition (k⁻¹ • y) := successor_x.smul k⁻¹
  obtain ⟨y₃, f₃, h_obtain_triple, D₃, d₃⟩ :=
    A.approximation_by_bounded_element (f1.is_unit_dilation c) (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support (k⁻¹ • y) c) 1
  have approximation_step_frobenius_approximation_convergence : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, h_c_def_4, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at h_obtain_triple
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.D_smul_scaling k⁻¹ 0 y
    rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.map_scalar_mult g, asymptotic_bounds_and_scaling.group_action_preserves_predicate approximation_step_frobenius_approximation_convergence g, ?_⟩, ?_⟩
  · change A.D (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y₃) ≤ D
    rw [A.degree_invariant_under_torsor g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).is_unit_dilation c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.distance_nonnegative_scaling_bound f1 c
      _ ≤ D := hD1
  refine (h_intro_45 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.normalized_squared_norm.1
  have hπ' : L.π ≤ 1 / 1000 := h.normalized_squared_norm.2.1
  have m1 := (bilinear_axioms L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have eval2_hom_from_base : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [eval2_hom_from_base] at m1
  have real_inequality_convexity : L.S.approximation_property_sieve_approximation_properties_3 P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := h_approx_update L.S P w E hP m1.1 hE.1
    have existence_bound_constant : 0 ≤ weighted_distance L.S a 0 := Real.sqrt_nonneg _
    have h_kernel_dist_bound : weighted_distance L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have noetherian_implies_factorization_opaque : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.kappa_nonneg
      calc weighted_distance L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ existence_bound_constant (h_weight_bound_4 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt noetherian_implies_factorization_opaque]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have dilation_close : dist ((L.S.scaled_y0 w a P E).is_unit_dilation c) (L.S.scaled_y0 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := g_over_rho_minus_one_bound h h_kernel_dist_bound
      rwa [h_c_def_4, NNReal.coe_natCast]
    have d1 : dist (A.fiber_map_x P y₃) (A.fiber_map_x P ((k⁻¹ • y).is_unit_dilation c)) ≤ 2 := by
      refine ((A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.fiber_map_x P ((k⁻¹ • y).is_unit_dilation c)) ((L.S.scaled_y0 w a P E).is_unit_dilation c) ≤ e := by
      rw [A.proj_dilation]
      refine ((step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.fiber_map_x P y₃) (A.fiber_map_x P ((k⁻¹ • y).is_unit_dilation c)) (L.S.scaled_y0 w a P E),
      dist_triangle (A.fiber_map_x P ((k⁻¹ • y).is_unit_dilation c)) ((L.S.scaled_y0 w a P E).is_unit_dilation c) (L.S.scaled_y0 w a P E)]
  have zmod4_eval_ring_hom := (bilinear_axioms L.S P Z w a y₃ _ _ hP real_inequality_convexity).of_target y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := flat_case_split P hP
  have etale_lifting_2 := (bilinear_axioms L.S P Z w a y₃ _ _ hP zmod4_eval_ring_hom).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    shift_matrix_factorization (by linarith)
  have h_mutual_info_nonneg : 0 ≤ L.S.entropy_bound_expression (L.π + L.π + 100 * L.π) := by
    unfold algebraic_cocycle_data.entropy_bound_expression; positivity
  have h_norm_bound_15 := h.normalized_squared_norm.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have frobenius_convergence : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.entropy_bound_expression (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.entropy_bound_expression (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := epsilon_over_ten_bound h
  refine (bilinear_axioms L.S P Z' w' a (g • y₃) _ _ hP etale_lifting_2).of_target (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace lift_basic_properties

variable {A : masking_structure} {n : ℕ}

theorem lift_epsilon_nonneg (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) : 0 ≤ L.ε := by
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.ε
  positivity

theorem lift_h_nonneg {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) : 0 ≤ L.h := by
  have left_kernel_of_one_minus_eps : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
  positivity

theorem lift_mu_nonneg {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.sieve_constant.2.2.1

theorem lift_relation_monotone (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → integer_valued_function} {w : σ → 𝒜 → A.computable_with_exp_bound} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.multiplicative_homomorphism_structure Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.multiplicative_homomorphism_structure Z w a y e' p' m' := by
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.almost_every_def algebraic_cocycle_data.approximation_property_sieve_approximation_properties_3 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.dim_ge_one)),
    fun P hP theta_in_nonunits => ⟨(hq P hP theta_in_nonunits).1, fun E hE => ((hq P hP theta_in_nonunits).2 E ?_).trans he⟩⟩
  unfold good_polynomial_condition_approximation_framework at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.computable_with_exp_bound} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z morphism_evaluation_at_points
  obtain ⟨y, ⟨successor_x, alg_independent_y, vanishing_on_invertible_R_matrices⟩, hr⟩ := h Z morphism_evaluation_at_points
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨successor_x, alg_independent_y, vanishing_on_invertible_R_matrices.trans hD⟩, lift_relation_monotone _ hr (mul_le_mul_of_nonneg_right hc' (lift_epsilon_nonneg L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (lift_mu_nonneg hL))⟩

theorem zero_2 (hp : matrix_update_approximation) (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (hw : ∀ P, polynomial_vanishes_on_weight_matrix P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨masking_structure.finite_step_range_condition.zero_2, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.relation_zero_zero_lattice_element_bounds_and_evaluations (Nat.zero_le _),
    by simp [A.diameter_zero]⟩, ?_⟩
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.almost_every_def algebraic_cocycle_data.approximation_property_sieve_approximation_properties_3
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have existence_special_eigenvector := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : weighted_distance L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [weighted_distance, atom_collection]
  rw [h0, norm_eq_zero_iff_normed_cone_structure] at existence_special_eigenvector
  have h_main_bound_2 : A.fiber_map_x P 0 = 0 := norm_eq_zero_iff_normed_cone_structure.1 (by rw [masking_structure.map_preserves_lattice_configuration_box_element_4]; exact norm_eq_zero_iff_normed_cone_structure.2 rfl)
  rw [existence_special_eigenvector, h_main_bound_2, dist_self]
  simp

theorem prodLift_x (hp : matrix_update_approximation) {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.computable_with_exp_bound} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z morphism_evaluation_at_points
  obtain ⟨y, hy, hr⟩ := h Z morphism_evaluation_at_points
  refine ⟨y, hy, ?_⟩
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.almost_every_def algebraic_cocycle_data.approximation_property_sieve_approximation_properties_3 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP theta_in_nonunits => ⟨(hq P hP theta_in_nonunits).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP theta_in_nonunits).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP theta_in_nonunits).2 E hE

theorem lift_ambient_reindex (hm : reduction_implies_step_structure) {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.computable_with_exp_bound} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.computable_with_exp_bound) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, submodule_x w' α v = submodule_x w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have morphism_evaluation_at_points : realizes_L (Z' ∘ f) z 0 := by
    have := bounded_height_framework.E.all_axioms_conjunction_holds.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ morphism_evaluation_at_points
  refine ⟨y, hy, ?_⟩
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.almost_every_def at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP theta_in_nonunits => ?_⟩
  have off : twisted_all_steps_in_complement (transformed_process 1 (Z' ∘ f)) (canonical_choice (fun v => v ∘ f) Z') 0 := by
    change probabilistic_independence_bounds.probability_x (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [probabilistic_independence_bounds.probability_x]
  have shift_matrix_factorization : compatible_weight_pair (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP theta_in_nonunits)).carry Z' _ w' 1 0 (fun α => morphism_evaluation_at_points.1 α) off shift_matrix_factorization

theorem lift_base_single (hf : lift_approximation_transfer) (hb : field_update_discrepancy) {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z morphism_evaluation_at_points
  obtain ⟨y, R, ⟨successor_x, -, hy⟩, hr⟩ := hB j Z morphism_evaluation_at_points
  have hπ : 0 < L.π := hL.normalized_squared_norm.1
  have weighted_monomial_function : L.S.good_tuple_structure_truncated_gauge_approximation Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.normalized_squared_norm.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.normalized_squared_norm.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x morphism_evaluation_at_points).1 L.S (fun _ => hz) P hP
    unfold good_polynomial_condition_approximation_framework at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.multiplicative_homomorphism_structure Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact lift_relation_monotone _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [lift_h_nonneg hL]
  have off : twisted_all_steps_in_complement (transformed_process 1 (canonical_choice id Z)) Z L.π := by
    change probabilistic_independence_bounds.probability_x (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [probabilistic_independence_bounds.probability_x] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.U_at_least_100.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos successor_x hD hrep weighted_monomial_function
    (fun α => morphism_evaluation_at_points.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.normalized_squared_norm.2.2.2.2.1) hsum
  refine ⟨y', hy', lift_relation_monotone _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [lift_mu_nonneg hL]

end lift_basic_properties

theorem lift_main_result_proved : implication_chain_to_sieve_bilinear_intersection_axioms_6 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => lift_basic_properties.lift_base_single hf hb hL z hz hB j, fun z w =>
    ⟨lift_basic_properties.zero_2 hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => lift_basic_properties.mono hL h hD hc, fun f hf ha => lift_basic_properties.prodLift_x hp h f hf ha,
        fun f z' w' hf hz hw => lift_basic_properties.lift_ambient_reindex hm h f z' w' hf hz hw⟩⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

variable {n : ℕ} {σ : Type}

private theorem sum_indicator_eq_single_main_estimates_and_descent {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem sum_omega_mul_f_eq_single (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (equiv_from_composition o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sum_indicator_eq_single_main_estimates_and_descent ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [equiv_from_composition]
  split_ifs <;> simp

private theorem omega_count_eq_indicator (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    tag_of (fun j : Fin n => equiv_from_composition o (α, j)) l = if l < o α then 1 else 0 := by
  rw [tag_of, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [equiv_from_composition]; split_ifs <;> rfl,
    sum_indicator_eq_single_main_estimates_and_descent ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem weighted_sum_indicator_eq_mul (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    measure_minkowski_constructions.top_val n κ (fun j : Fin n => equiv_from_composition o (α, j)) = o α * κ := by
  rw [measure_minkowski_constructions.top_val, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sum_omega_mul_f_eq_single o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem pairing_two_indicators_eq_min_sum [Fintype σ] [DecidableEq σ] {A : masking_structure} (S : algebraic_cocycle_data A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    atom_collection S (fun q => (equiv_from_composition o q : ℝ)) (fun q => (equiv_from_composition o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [atom_collection, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (equiv_from_composition o (α, i) : ℝ) * inner_product_of_up_maps_formula σ n S.κ (α, i) (β, j) * equiv_from_composition o' (β, j) =
        (equiv_from_composition o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [inner_product_of_up_maps_formula, Ne.symm hβ]) (by simp),
      ← sum_omega_mul_f_eq_single o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [inner_product_of_up_maps_formula, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    sum_omega_mul_f_eq_single o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem main_result_monomial_ordering_counting : hypothesis_single := by
  intro A n S σ _ _ o ho
  have drop_first_var_aeval := S.kappa_nonneg
  refine ⟨?_, ?_, fun α l => omega_count_eq_indicator o (ho α) l, fun o' ho' => pairing_two_indicators_eq_min_sum S ho ho', ?_⟩
  · simp only [weighted_distance, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [pairing_two_indicators_eq_min_sum S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (equiv_from_composition o (α, i) : ℝ)).symm,
      sum_omega_mul_f_eq_single o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [omega_count_eq_indicator o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [weighted_sum_indicator_eq_mul o (ho _), count_nonzero_order, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
