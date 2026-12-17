import Proofs.weighted_seminorm_framework
import Proofs.growth_bound_predicates_2
import Proofs.descent_approx_framework
import Proofs.diophantine_approx_transfer_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open scoped BoundedContinuousFunction
theorem diophantine_implication_chain_descent_approximation_framework : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → matrix_determinant_diophantine_approximation.linear_independence_bound_exponent_48 → diophantine_approximation_56 → growth_bound_condition_descent_approximation_framework → good_triples_height → hypothesis_d_descent_approximation_framework := by
  intro h_regularization h_gen_result h_intro_var_55 h_last_component_11 h_intro_124 η hη D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨combined_param, tau_pow_mem_A, -, hA⟩ := h_intro_var_55 η hη D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨supported_by_K_only, tau_map, -, hL⟩ := h_last_component_11 D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨countable_mv_polynomial, hM⟩ := h_gen_result D₀ h_k_g_snd.exists_decomposition.1 n
  obtain ⟨c, hermitian_matrix_eq, supported_by_k_3, hc⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.exists_implies_eventually_at_top <| show ∃ c : ℕ, combined_param ≤ c ∧ supported_by_K_only ≤ c ∧ 3 * (combined_param + (supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param) +
      2 * (5 ^ combined_param * 3 ^ ((supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param) * ((supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param + 1).factorial) + 1 ≤ c from
    ⟨3 * (combined_param + (supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param) + 2 * (5 ^ combined_param * 3 ^ ((supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param) *
      ((supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param + 1).factorial) + 1 + combined_param + supported_by_K_only, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t h_discriminant_3 hn hBC h_poly_comb_prop Γ Y B h_intro_var_3 k k₀ N z f hk hk₀ hB theta_span_submodule_2 hf
  have hΓ : Γ ≤ D.tag_of 3 := h_intro_var_3.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := h_regularization D
  have gram_det_result : ∀ y ∈ D.X, 0 < inner_product_of_Z_up D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have pfaffian_as_determinant_of_submatrix : 2 ≤ X + Y + 2 := by omega
  have c_lt_two_pow : c < 2 ^ c := Nat.lt_two_pow_self
  have h_analytic_at_3 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left pfaffian_as_determinant_of_submatrix c
  have h_le_k0 : combined_param ≤ k₀ := by omega
  have algebra_map_mem_2 : (X + 2) ^ supported_by_K_only ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) supported_by_K_only) (Nat.pow_le_pow_right (by omega) supported_by_k_3)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, h_u_zero, h_remaining_11, h_u_2⟩ := hL D ι X t h_discriminant_3 hn hBC h_poly_comb_prop B k₀ algebra_map_mem_2
  have degree_bound_struct : poly_degree_bound_structure D Γ 1 k₀ u₀ := condition_monotone_subgroup h_u_zero.1 hΓ
  have hde : derivation_as_end D ≤ n := by
    unfold derivation_as_end good_dim
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ countable_mv_polynomial * Y * (k₀ + k + 1) ^ derivation_as_end D := ⟨_, rfl⟩
  try have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq hd₀
  have h_d0_bound_2 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (countable_mv_polynomial + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ countable_mv_polynomial ≤ (X + Y + k + k₀ + 2) ^ countable_mv_polynomial := Nat.pow_le_pow_left (by omega) countable_mv_polynomial
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ derivation_as_end D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ countable_mv_polynomial * Y * (k₀ + k + 1) ^ derivation_as_end D ≤ (X + Y + k + k₀ + 2) ^ countable_mv_polynomial * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (countable_mv_polynomial + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ supported_by_K_only := ⟨_, rfl⟩
  try have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq hP
  have one_le_b : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have log_le_id : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  try have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq hκ
  have h_kappa_ge_one : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have h_softplus_cont_diff : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ supported_by_K_only + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 log_le_id)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ combined_param ≤ B := by
    have := exponential_bound_inequality_descent_approximation_framework (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y combined_param supported_by_K_only (countable_mv_polynomial + n + 1) c (by omega) (by omega) (by omega)
      h_d0_bound_2 (by omega) hc hB h_softplus_cont_diff
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → vec_2 D.n ℝ → ℂ), (∀ i, poly_degree_bound_structure D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F h_discriminant_3 hn hBC h_intro_var_3 h1 h2
  have factorial_degree_bound : ∀ a, bounded_commutator_data D (integrality_conditions_main ι y₀) t η Γ B (B ^ c) k (linear_combination_def_descent_approximation_framework f a) := fun a => linear_combination_preserves_condition (fun j => (hf j).1) a
  have analytic_structure_prop : ∀ a, bounded_commutator_data D (integrality_conditions_main ι y₀) t η Γ B (B ^ combined_param) k (linear_combination_def_descent_approximation_framework f a) :=
    fun a => poincare_series_bound_monotone (factorial_degree_bound a) (Nat.pow_le_pow_right hB1 hermitian_matrix_eq)
  have h_measure_bound_4 : ∀ j i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation at this; exact this
  have h_norm_sum_bound : ∀ a i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => norm_bound_linear_combination_descent_approximation_framework a (fun j => f j i l) y (fun j => h_measure_bound_4 j i l hl y hy)
  have h_degree_bound_41 : ∀ a i l y, morphism_data_spectral_diophantine_framework D B (t i) l → y ∈ symplectic_structure D (over_morphism_component_properties l) → poly_degree_bound_structure D Γ l k (linear_combination_def_descent_approximation_framework f a i l) := by
    intro a i l y hl hy
    have h := factorial_degree_bound a
    unfold bounded_commutator_data holds_free_lattice_evaluation at h
    unfold poly_degree_bound_structure
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [conjugate_l_is_l hcomm] at e
  have diag_conjugator_low_eigenvalue : ∀ a i l y, morphism_data_spectral_diophantine_framework D B (t i) l → y ∈ symplectic_structure D (over_morphism_component_properties l) → ∀ M : ℝ,
      (∀ y' ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * linear_combination_def_descent_approximation_framework f a i l) y' ≤ M) →
        p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have kernel_nonzero : (p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) '' symplectic_structure D (over_morphism_component_properties l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) '' symplectic_structure D (over_morphism_component_properties l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact h_norm_sum_bound a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (h_u_2 Γ Y k (linear_combination_def_descent_approximation_framework f a i l) _ i l h_intro_var_3 hl (h_degree_bound_41 a i l y hl hy)).2 hk
      (isLUB_csSup kernel_nonzero hbdd)
    calc p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y ≤ sSup (p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) '' symplectic_structure D (over_morphism_component_properties l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le
  have hgb : ∀ j (p : index_set_type D t B), ‖eval_scaled_function (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_of_scaled_eval]
    show p_adic_norm_formula D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [weighted_seminorm_product]
    have a1 := h_remaining_11 _ (mem_image_subset_domain p.2.2)
    have a2 := h_measure_bound_4 j _ _ p.2.1 _ p.2.2
    have a3 := weighted_seminorm_nonneg D k (f j p.1.1 p.1.2.1) p.1.2.2
    have a_le_t_minus_invR_times_J_with_Q := weighted_seminorm_nonneg D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (index_set_type D t B →ᵇ ℂ),
      g = fun j => bounded_continuous_function_from_eval (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have linear_dep_witness : ∀ (a : Fin (N + 1) → ℂ) (p : index_set_type D t B),
      (∑ j, a j • g j) p = eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, bounded_continuous_function_coeval, eval_scaled_function, linear_combination_def_descent_approximation_framework, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (index_set_type D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, poly_degree_bound_structure D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = eval_scaled_function (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', automorphic_sum hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold eval_scaled_function; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, automorphic_zero, fun p => by simp [eval_scaled_function]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, automorphic_scalar_multiple hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold eval_scaled_function; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have h_span_membership_4 : ∀ φ, φ ∈ V ↔ ∃ w, poly_degree_bound_structure D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = eval_scaled_function (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have finrank_eq_4 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, poly_degree_bound_structure D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : index_set_type D t B →ᵇ ℂ) p = eval_scaled_function (k₀ + k) (fun _ _ => w) p := fun φ => (h_span_membership_4 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : index_set_type D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(inner_product_of_Z_up D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold eval_scaled_function; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (mem_image_subset_domain p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => theta_span_submodule_2.2 _ (hW φ).1
    choose b hb using hb
    have h_lin_indep_2 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := h_lin_indep_2.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (index_set_type D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have h_poly_exists : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have measurable_g : ∀ i l y, morphism_data_spectral_diophantine_framework D B (t i) l → y ∈ symplectic_structure D (over_morphism_component_properties l) → p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply diag_conjugator_low_eigenvalue a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (index_set_mk i l y' hl hy')
      rw [linear_dep_witness, norm_of_scaled_eval] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have h_g_monotone : ∀ i l, linear_combination_def_descent_approximation_framework f a i l = (m : ℂ) • linear_combination_def_descent_approximation_framework f a' i l := by
      intro i l; funext y
      have h_eq_bound : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [linear_combination_def_descent_approximation_framework, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h_pos_expr : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h_ring_expand : bounded_by_constant_descent_approximation_framework D t B k (linear_combination_def_descent_approximation_framework f a') 1 := by
      unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation; intro i l hl y hy
      have h1 := measurable_g i l y hl hy
      rw [h_g_monotone, weighted_seminorm_scalar_mul, h_pos_expr] at h1
      nlinarith [weighted_seminorm_nonneg D k (linear_combination_def_descent_approximation_framework f a' i l) y]
    obtain ⟨v', hv', h_valuations_separate⟩ := hA D ι X t h_discriminant_3 hn hBC h_poly_comb_prop Γ Y B h_intro_var_3 k k₀ κ (linear_combination_def_descent_approximation_framework f a') u₀ h_le_k0 hBA (analytic_structure_prop a')
      h_ring_expand degree_bound_struct h_remaining_11
    unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation at h_valuations_separate
    have h_kappa_2 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : index_set_type D t B, ‖eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p -
        eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (h_g_monotone p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p - eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a' i l - v') p := by
        unfold eval_scaled_function
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(inner_product_of_Z_up D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, h_pos_expr, norm_of_scaled_eval]
      exact mul_le_mul_of_nonneg_left (h_valuations_separate _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : index_set_type D t B, ‖eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [linear_dep_witness] at h2
      have h3 := norm_sub_norm_le (eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p)
        (eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨bounded_continuous_function_from_eval (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (h_span_membership_4 _).mpr ⟨(m : ℂ) • v', automorphic_scalar_multiple hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - bounded_continuous_function_from_eval (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, bounded_continuous_function_coeval, linear_dep_witness]
      exact hdiff p
    have h_det_nonzero : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have modular_difference_expression_derivative : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have h_exp_bound_12 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log modular_difference_expression_derivative, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - bounded_continuous_function_from_eval (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul h_det_nonzero hnorm (norm_nonneg _) modular_difference_expression_derivative.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h_exp_bound_12 modular_difference_expression_derivative.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ modular_difference_expression_derivative.ne', one_mul]
  have u_r_nonneg := h_intro_124 (index_set_type D t B →ᵇ ℂ) U V (min N d₀) finrank_eq_4 h_poly_exists
  have not_indep_x : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have h_ring_extension : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := h_ring_extension.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans u_r_nonneg
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp not_indep_x
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold holds_free_lattice_evaluation
  intro i l hl y hy
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y' ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * linear_combination_def_descent_approximation_framework f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (index_set_mk i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [linear_dep_witness] at h1
    have h2 := norm_of_scaled_eval (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) (index_set_mk i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := diag_conjugator_low_eigenvalue a i l y hl hy 0 house_zero_eq_zero_house_function_and_theta_polynomials
  rw [mul_zero] at h1
  have h2 : p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y = 0 := le_antisymm h1 (weighted_seminorm_nonneg _ _ _ _)
  unfold p_adic_norm_formula at h2
  have hsq : 0 < √(inner_product_of_Z_up D y ^ k) := Real.sqrt_pos.mpr (pow_pos (gram_det_result y (mem_image_subset_domain hy)) k)
  have h3 : ‖linear_combination_def_descent_approximation_framework f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [linear_combination_def_descent_approximation_framework, Finset.sum_apply] using h3
end almost_complex_lattice_automorphic.descent_approximation_framework
