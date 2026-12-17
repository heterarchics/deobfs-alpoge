import Proofs.bounded_freeness_reduction
import Proofs.nilpotent_orthogonal_complement
import Proofs.phragmen_lindelof_decay
import Proofs.group_action_transform

set_option autoImplicit false
noncomputable section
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
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y : vec_2 D.n ℝ} {𝒥 f : vec_2 D.n ℝ → ℂ}
  {Γ : Subgroup (gl_int D.n)} {S : Matrix (fin_g_coproduct g) (Fin g) ℝ}

abbrev scaling_existence_property (D : data_bundle_almost_complex_lattice_automorphic) := grw (fun y : D.X => 1 + ‖y.1‖) fun y => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 y.1
theorem membership_in_growth_class : f ∈ D.tempered_analytic_functions ↔ D.smooth_decay_condition f ∧ (fun y : D.X => f y) ∈ scaling_existence_property D := and_congr_right' ⟨fun ⟨C, e, h⟩ => ⟨|C|, e, abs_nonneg C,
  fun y => (h y y.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩, fun ⟨C, e, _, h⟩ => ⟨C, e, fun y m => h ⟨y, m⟩⟩⟩
theorem mem_l2_of_dominated_by_l2 {φ : D.X → ℂ} {ψ : D.X → ℝ} (a : (fun y => (ψ y : ℂ)) ∈ scaling_existence_property D) (h : ∀ y, ‖φ y‖ ^ 2 ≤ ψ y) : φ ∈ scaling_existence_property D :=
  let ⟨C, e, c, k⟩ := add_mem (one_mem (scaling_existence_property D)) a
  ⟨C, e, c, fun y => le_trans (by
    refine le_trans ?_ (re_le_norm _)
    simp only [Pi.add_apply, Pi.one_apply, add_re, one_re, ofReal_re]
    nlinarith [h y]) (k y)⟩
theorem linear_map_plus_const_linear_growth_bound {ι κ : Type} [Fintype ι] [Fintype κ] (F : vec_2 D.n ℝ →ₗ[ℝ] ι → κ → ℝ) (c : ι → κ → ℝ) :
    ∃ C > 0, ∀ y i j, |(F y + c) i j| ≤ C * (1 + ‖y‖) := ⟨‖LinearMap.toContinuousLinearMap F‖ + ‖c‖ + 1, by positivity, fun y i j =>
  ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_add_le_of_le ((LinearMap.toContinuousLinearMap F).le_opNorm y) le_rfl))).trans
    (by nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap F), norm_nonneg y, mul_nonneg (norm_nonneg c) (norm_nonneg y)])⟩
theorem homogeneous_poly_eval_growth_bound {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) : ∃ C, ∀ v, ‖MvPolynomial.eval v P‖ ≤ C * ‖v‖ ^ k :=
  ⟨∑ μ ∈ P.support, ‖P.coeff μ‖, fun v => by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ m => ?_
    rw [norm_mul, norm_prod, ← h (MvPolynomial.mem_support_iff.1 m), Finsupp.weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact norm_le_pi_norm v _⟩

theorem uniform_bound_on_compact_set (a : D.cone_data_approximation_admissibility) (R : Finset (gl_int D.n)) : ∃ ρ, ∀ δ ∈ R, ∀ c, ‖c‖ ≤ 6 → ∀ x ∈ a.K, ‖multiplicative_action_instance δ (exp_quadratic_approx ((1 : ℝ) • local_index_type a c) *ᵥ x)‖ ≤ ρ := by
  have discriminant_coeff : Continuous (local_index_type a) := continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  have combined_param : Continuous (ad D.L ℝ) := (almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional
  have c_i_in_E : Continuous (exp_quadratic_approx (D := D)) := (continuous_const.add combined_param).add ((combined_param.pow 2).const_smul (2⁻¹ : ℝ))
  obtain ⟨ρ, h⟩ := ((isCompact_closedBall (0 : vec_2 a.m ℝ) 6).prod a.annihilator_is_zero.1).exists_bound_of_continuousOn
    (f := fun u (δ : R) => multiplicative_action_instance δ.1 (exp_quadratic_approx ((1 : ℝ) • local_index_type a u.1) *ᵥ u.2)) (continuous_pi fun δ => continuous_const.matrix_mulVec
      ((c_i_in_E.comp ((discriminant_coeff.comp continuous_fst).const_smul (1 : ℝ))).matrix_mulVec continuous_snd)).continuousOn
  exact ⟨ρ, fun δ d c l x m => (norm_le_pi_norm (fun δ : R => multiplicative_action_instance δ.1 (exp_quadratic_approx ((1 : ℝ) • local_index_type a c) *ᵥ x)) ⟨δ, d⟩).trans
    (h (c, x) ⟨mem_closedBall_zero_iff.2 l, m⟩)⟩
theorem bounded_function_on_geodesic_ball (L : filtration_pair D Γ Y) (hf : poly_degree_bound_structure D Γ 1 k f) (a : D.cone_data_approximation_admissibility) : ∃ C, ∀ x ∈ a.K, ∀ c (s : ℝ) y, is_fixed_point_condition D (G a c s) x y → p_adic_norm_formula D k f y ≤ C := by
  obtain ⟨R, -, hR⟩ := bounded_coset_covering L
  obtain ⟨ρ, hρ⟩ := uniform_bound_on_compact_set a R
  obtain ⟨A, e, a0, hA⟩ := (membership_in_growth_class.1 (equivariant_function_characterization_filtered_ring_approximation.1 hf).1).2
  refine ⟨A * (1 + ρ) ^ e, fun x m c s y t₀ => ?_⟩
  have hx := a.annihilator_is_zero.2 m
  obtain ⟨γ, g1, g2, eta2_over_eta3_cubed⟩ := indicator_nnreal_module_map_teichmuller property_N a 3 fun j => ⌊s * c j / 6⌋
  have t := H.eigenvector_property_of_scaled_map a (fun j => s * c j - ⌊s * c j / 6⌋ * 6) hx 1
  have t' := (hom_composition_action property_N hx (H.G_is_in_domain _ _ _) t (gamma_decomposition_galois_analytic_approximation g2).1).1 ((gamma_decomposition_galois_analytic_approximation g2).2.2 _ t.1)
  rw [show integer_cast_bound_at_level D γ * G a _ _ = G a c s by
    rw [eta2_over_eta3_cubed, G, G, ← (property_N D).2.1]
    exact congrArg (fun z => D.e2 (a.cone_vector z)) (funext fun j => by
      simp only [unit_conjugate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  obtain ⟨δ, d1, d2, d3⟩ := hR _ (inv_mem g1)
  have m' := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (gamma_in_level3_implies_L_property d2) t.1
  rw [← descent_approximation_framework.filtered_ring_approximation.equivariant_value_invariance H.small_nats_distinct_mod_p_private (L.1 d3) t₀.1 ((equivariant_function_characterization_filtered_ring_approximation.1 hf).2 _ d3 _ t₀.1), ← trace_via_single_entries property_N hx (H.G_is_in_domain _ _ _) t₀,
    trace_via_single_entries property_N hx (H.G_is_in_domain _ _ _) t', ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]
  refine (H.ball_bounds m').trans ((hA ⟨_, m'⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (hρ δ d1 _ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) x m)) e) a0))
  exact (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (by norm_num))).trans_le (Int.sub_floor_div_mul_lt _ (by norm_num)).le

variable (h : transfer_structure_embedding_tower_proportionality D 1 r τ B q)
include h
theorem representation_anti_derivation_properties (u v : vec_2 D.n ℝ) : anti_commutes_with_J (continuous_linear_map_pi_proj r u) ∧ continuous_linear_map_pi_proj r u * continuous_linear_map_pi_proj r v - continuous_linear_map_pi_proj r v * continuous_linear_map_pi_proj r u = continuous_linear_map_pi_proj r ⁅u, v⁆ := h.lie u v (one_power_is_identity u) (one_power_is_identity v)
theorem matrix_product_linear_growth_bound {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι (fin_g_coproduct g) ℝ) (E : Matrix (fin_g_coproduct g) κ ℝ) :
    ∃ C > 0, ∀ y ∈ D.X, ∀ i j, |(A * cast_to_complex (τ y) * E) i j| ≤ C * (1 + ‖y‖) := by
  obtain ⟨ζ, -, -, -, e⟩ := h.exists_commute
  refine (linear_map_plus_const_linear_growth_bound ⟨⟨fun y => A * (2 : ℝ) • continuous_linear_map_pi_proj r y * E, fun u v => by rw [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]; rfl⟩,
    fun c u => show A * (2 : ℝ) • continuous_linear_map_pi_proj r (c • u) * E = c • (A * (2 : ℝ) • continuous_linear_map_pi_proj r u * E) by
      rw [map_smul, smul_comm, Matrix.mul_smul, Matrix.smul_mul]⟩ (A * ζ * E)).imp fun C => And.imp_right fun k y m i j => ?_
  rw [(e y (X_in_W_level_set m)).2, Matrix.mul_add, Matrix.add_mul]
  exact k y i j
theorem constant_matrix_map_is_L2 (S : Matrix (fin_g_coproduct g) (Fin g) ℝ) : (fun y : D.X => (exists_renaming_subgroup (τ y) S : ℂ)) ∈ scaling_existence_property D := by
  obtain ⟨C, c0, k⟩ := matrix_product_linear_growth_bound h (-(Sᵀ * J (Fin g) ℝ)) S
  refine ⟨g.factorial * C ^ g, g, by positivity, fun y => ?_⟩
  have := det_le (abv := AbsoluteValue.abs) (k y y.2)
  rwa [Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc, Matrix.neg_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_neg, AbsoluteValue.abs_apply,
    ← Real.norm_eq_abs, ← norm_real] at this

theorem ad_product_zero_on_level_two (a : D.cone_data_approximation_admissibility) (m : x ∈ a.K) (i j : Fin a.m) : continuous_linear_map_pi_proj r (int_to_real_matrix_map (a.N i)) * continuous_linear_map_pi_proj r (int_to_real_matrix_map (a.N j)) = 0 := by
  obtain ⟨ζ, -, -, -, e⟩ := h.exists_commute
  obtain ⟨R, hR⟩ := a.extract_witness_from_existential_bounded_field_degree_framework
  have k : ∀ c : vec_2 a.m ℝ, (∀ j, 0 ≤ c j) → continuous_linear_map_pi_proj r (local_index_type a c) * continuous_linear_map_pi_proj r (local_index_type a c) = 0 := fun c c0 => Matrix.ext fun u v => by
    have matrix_entry_bound_conjTranspose := (continuous_linear_map_pi_proj r).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : vec_2 D.n ℝ) R).exists_bound_of_continuousOn (f := fun w =>
      ((((2 : ℝ) • continuous_linear_map_pi_proj r w + ζ) * continuous_linear_map_pi_proj r (local_index_type a c) + continuous_linear_map_pi_proj r (local_index_type a c) * ((2 : ℝ) • continuous_linear_map_pi_proj r w + ζ)) u v,
        (((2 : ℝ) • continuous_linear_map_pi_proj r w + ζ) * ((2 : ℝ) • continuous_linear_map_pi_proj r w + ζ) + 1) u v)) (Continuous.continuousOn (by fun_prop))
    by_contra z
    have z0 := abs_pos.2 z
    obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2 * |C| < t * |(continuous_linear_map_pi_proj r (local_index_type a c) * continuous_linear_map_pi_proj r (local_index_type a c)) u v| :=
      ⟨2 * |C| / _ + 1, le_add_of_nonneg_left (by positivity), by rw [add_mul, div_mul_cancel₀ _ z0.ne']; linarith⟩
    have p : ∀ j, 0 ≤ t * c j := fun j => mul_nonneg (by linarith) (c0 j)
    obtain ⟨y, hy⟩ := a.pos (fun j => I * (t * c j : ℝ)) (fun j => by simpa using p j) x (a.annihilator_is_zero.2 m)
    have matrix_right_inverse := norm_prod_le_iff.1 ((hC _ (mem_closedBall_zero_iff.2 (hR _ p x m y hy))).trans (le_abs_self C))
    have matrix_left_inverse := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (linear_poly_eval h hy.1)).1
    rw [show (∑ j, (t * c j / 2) • fun i => (a.N j i : ℝ)) = (t / 2) • local_index_type a c by
      simp only [local_index_type, Finset.smul_sum, smul_smul, H.integer_vector_coeq_real, div_mul_eq_mul_div], show (2 : ℝ) • continuous_linear_map_pi_proj r (y + (t / 2) • local_index_type a c) + ζ =
        cast_to_complex (τ y) + t • continuous_linear_map_pi_proj r (local_index_type a c) by rw [(e y (X_in_W_level_set hy.1)).2, map_add, map_smul, rho_linear_map_apply]; module] at matrix_right_inverse
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, matrix_left_inverse, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_le] at matrix_right_inverse
    rcases abs_cases ((continuous_linear_map_pi_proj r (local_index_type a c) * continuous_linear_map_pi_proj r (local_index_type a c)) u v) with ⟨w, -⟩ | ⟨w, -⟩ <;> rw [w] at t2 <;>
      nlinarith [matrix_right_inverse.1.1, matrix_right_inverse.1.2, matrix_right_inverse.2.1, matrix_right_inverse.2.2, abs_nonneg C]
  have s : ∀ i j : Fin a.m, (0 : ℝ) ≤ (Pi.single i 1 : vec_2 a.m ℝ) j := fun i j => by by_cases e : j = i <;> simp [e]
  have matrix_right_inverse := fun i => k _ (s i)
  have matrix_left_inverse := k (Pi.single i 1 + Pi.single j 1) fun l => add_nonneg (s i l) (s j l)
  have unit_shift_lemma := (representation_anti_derivation_properties h (int_to_real_matrix_map (a.N i)) (int_to_real_matrix_map (a.N j))).2
  rw [show local_index_type a _ = local_index_type a (Pi.single i 1) + local_index_type a (Pi.single j 1) by simp only [local_index_type, Pi.add_apply, add_smul, Finset.sum_add_distrib],
    map_add, add_mul, mul_add, mul_add, matrix_right_inverse, matrix_right_inverse, H.linear_combination_single_basis_phragmen_lindelof_decay, H.linear_combination_single_basis_phragmen_lindelof_decay] at matrix_left_inverse
  rw [bracket_cast_eq_ad_mulVec, (a.mapped_G_satisfies_condition i j i).1, show int_to_real_matrix_map 0 = 0 from map_zero (int_to_real_addMonoidHom _), map_zero] at unit_shift_lemma
  linear_combination (norm := module) (2 : ℝ)⁻¹ • matrix_left_inverse + (2 : ℝ)⁻¹ • unit_shift_lemma

theorem existence_of_invariant_section (a : D.cone_data_approximation_admissibility) : ∃ S, auxiliary_structure_hypotheses_transcendence_flatness_framework S ∧ ∀ x ∈ a.K, ∀ c (s : ℝ) y, is_fixed_point_condition D (G a c s) x y → exists_renaming_subgroup (τ y) S = exists_renaming_subgroup (τ x) S := by
  have e : ∀ j, toR (∑ k, (a.N j k : ℚ) • r k) = continuous_linear_map_pi_proj r (int_to_real_matrix_map (a.N j)) := fun j => Matrix.ext fun u v => by
    simp [toR, continuous_linear_map_pi_proj, Fintype.linearCombination_apply, Matrix.sum_apply]
  let ι : matrix_over g ℚ →+* matrix_over g ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  obtain ⟨S, s1, s2⟩ := nodal_derivative_expansion (n := fun j : a.K × Fin a.m => ∑ k, (a.N j.2 k : ℚ) • r k) (fun j => inj (by
    rw [map_add, map_mul, map_mul, map_zero, show ι (J (Fin g) ℚ) = J (Fin g) ℝ by ext (i | i) (j | j) <;> simp [ι, J, one_apply, apply_ite]]
    exact (e j.2 ▸ (representation_anti_derivation_properties h _ 0).1 : anti_commutes_with_J (toR _)))) fun i j => inj ((map_mul ι _ _).trans
      ((congrArg₂ _ (e _) (e _)).trans ((ad_product_zero_on_level_two h a i.1.2 _ _).trans (map_zero ι).symm)))
  refine ⟨S, s1, fun x m c s y t => congrArg det (sub_eq_zero.1 ?_)⟩
  have z : continuous_linear_map_pi_proj r (s • local_index_type a c) * S = 0 := by
    simp only [local_index_type, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul, ← e, fun j => s2 (⟨x, m⟩, j), smul_zero, Finset.sum_const_zero]
  have k : ∀ v : vec_2 D.n ℝ, Sᵀ * (J (Fin g) ℝ * continuous_linear_map_pi_proj r ⁅s • local_index_type a c, v⁆) * S = 0 := fun v => by
    rw [← (representation_anti_derivation_properties h _ v).2, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_right (representation_anti_derivation_properties h _ v).1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, z, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg]
    rw [← Matrix.mul_assoc, ← transpose_mul, z, transpose_zero, Matrix.zero_mul, neg_zero, sub_zero]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, neg_j_times_tau, neg_j_times_tau, neg_sub_neg, ← neg_sub, ← mul_sub, R.tau_difference_formula h (X_in_W_level_set t.1) (X_in_W_level_set (a.annihilator_is_zero.2 m)),
    matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.real_inverse_unique (H.G_real_coe_incidence a c s ▸ t :), H.exp_approx_action_on_vector, add_assoc, add_sub_cancel_left]
  simp only [map_add, map_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, k,
    smul_zero, add_zero, neg_zero]

variable (coefficient_true_branch : section_retraction_structure D 1 τ p b 𝒥)
include coefficient_true_branch
theorem log_ratio_bounded {𝒯 : _} (L : matrix_quadratic_form_bounds.filtration_pair g M 𝒯) {P : MvPolynomial _ ℂ} (a : P.IsHomogeneous (2 * b)) :
    (fun y => 𝒥 y * MvPolynomial.eval (rational_theta_series M (τ y)) P) ∈ D.tempered_analytic_functions := by
  obtain ⟨C₀, c0, e⟩ := coefficient_true_branch.p_adic_norm_formula
  obtain ⟨_, -, C, c1, k⟩ := unit_and_element_exist_for_X L
  obtain ⟨C₁, c2, matrix_right_inverse⟩ := matrix_product_linear_growth_bound h (1 : matrix_over g ℝ) (J (Fin g) ℝ)
  obtain ⟨C₂, matrix_left_inverse⟩ := homogeneous_poly_eval_growth_bound a
  obtain ⟨C₃, c, unit_shift_lemma, -⟩ := (H.small_nats_distinct_mod_p_private D).2.2.2.2
  simp only [Matrix.one_mul] at matrix_right_inverse
  refine membership_in_growth_class.2 ⟨(good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).mul_mem coefficient_true_branch.jet_implies.1 (composition_preserves_property_main_reduction_assembly h coefficient_true_branch ((matrix_quadratic_form_bounds.index_type_option_holds g M 𝒯 L).2.2.2.2.2.2.2 _ P a).jet_implies),
    mem_l2_of_dominated_by_l2 (ψ := fun y => C₀ * C₂ ^ 2 * (C * C₁ ^ g) ^ b * |C₃| ^ p * (1 + ‖y.1‖) ^ (g * b + c * p))
      ⟨_, _, by positivity, fun y => ((norm_real _).trans (abs_of_nonneg (by positivity))).le⟩ fun y => ?_⟩
  have n0 := (linear_poly_eval h y.2).2.det_pos
  have g_at_base := weight_positive_phragmen_lindelof_decay y.2
  have n1 : 0 ≤ nonunit_iff_valuation_lt_one M (τ y) := by rw [nonunit_iff_valuation_lt_one]; positivity
  calc _ = ‖𝒥 y‖ ^ 2 * ‖MvPolynomial.eval (rational_theta_series M (τ y)) P‖ ^ 2 * 1 ^ p := by rw [one_pow, mul_one, ← mul_pow, ← norm_mul]
    _ ≤ ‖𝒥 y‖ ^ 2 * (C₂ * ‖rational_theta_series M (τ y)‖ ^ (2 * b)) ^ 2 * (|C₃| * (1 + ‖y.1‖) ^ c * inner_product_of_Z_up D y) ^ p := by
      gcongr
      exacts [matrix_left_inverse _, (unit_shift_lemma y y.2).2.2.2.1.trans (by gcongr; exact le_abs_self _)]
    _ = C₀ * C₂ ^ 2 * nonunit_iff_valuation_lt_one M (τ y) ^ b * (|C₃| * (1 + ‖y.1‖) ^ c) ^ p := by
      rw [mul_pow _ (inner_product_of_Z_up D y), mul_comm _ (inner_product_of_Z_up D y ^ p), mul_mul_mul_comm, e y (X_in_W_level_set y.2), nonunit_iff_valuation_lt_one]
      ring
    _ ≤ C₀ * C₂ ^ 2 * (C * (C₁ * (1 + ‖y.1‖)) ^ g) ^ b * (|C₃| * (1 + ‖y.1‖) ^    c) ^ p := by
      gcongr
      exact (k _ (linear_poly_eval h y.2)).2 _ (by positivity) (matrix_right_inverse y y.2)
    _ = _ := by
      beta_reduce
      generalize 1 + ‖y.1‖ = t
      ring

theorem p_adic_lift_bound (L : filtration_pair D Γ Y) (hf : poly_degree_bound_structure D Γ 1 (p * k) f) (a : D.cone_data_approximation_admissibility) : ∃ S C, auxiliary_structure_hypotheses_transcendence_flatness_framework S ∧ ∀ y ∈ a.set,
    p_adic_norm_formula D (p * k) f y ^ 2 * exists_renaming_subgroup (τ y) S ^ (b * k) ≤ C := by
  obtain ⟨C₀, c0, e⟩ := coefficient_true_branch.p_adic_norm_formula
  obtain ⟨S, s1, s2⟩ := existence_of_invariant_section h a
  obtain ⟨C, matrix_right_inverse⟩ := bounded_function_on_geodesic_ball L hf a
  obtain ⟨A, c, a0, matrix_left_inverse⟩ := constant_matrix_map_is_L2 h S
  obtain ⟨ρ, unit_shift_lemma⟩ := a.annihilator_is_zero.1.isBounded.exists_norm_le
  have n := fun y m => R.nonvanishing_of_jacobian h c0 e (X_in_W_level_set (y := y) m)
  have e1 : ∀ y ∈ D.X, ‖smul_zero_is_zero (τ y) S ^ b / 𝒥 y ^ 1‖ ^ 2 = C₀⁻¹ * exists_renaming_subgroup (τ y) S ^ b * inner_product_of_Z_up D y ^ p := fun y m => by
    rw [norm_div, div_pow, pow_one, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 (n y m))), mul_assoc, mul_comm (inner_product_of_Z_up D y ^ p), e y (X_in_W_level_set m),
      norm_pow, pow_right_comm, ← log2_color_count (linear_poly_eval h m) s1.1, mul_mul_mul_comm, inv_mul_cancel₀ c0.ne', one_mul, mul_pow]
  have m1 : (fun y => smul_zero_is_zero (τ y) S ^ b / 𝒥 y ^ 1) ∈ D.tempered_analytic_functions := membership_in_growth_class.2 ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem (composition_preserves_property_main_reduction_assembly h coefficient_true_branch (u := (smul_zero_is_zero · S))
    (R.differentiable_det_of_matrix_entries fun i j => by
      simp only [mul_apply, tau_matrix, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply, of_apply]
      fun_prop).differentiableOn) b) coefficient_true_branch.jet_implies.1 n 1, mem_l2_of_dominated_by_l2 (ψ := fun y => C₀⁻¹ * exists_renaming_subgroup (τ y) S ^ b) (by
        simp only [ofReal_mul, ofReal_pow]
        exact (scaling_existence_property D).smul_mem ((scaling_existence_property D).pow_mem (constant_matrix_map_is_L2 h S) b) (C₀⁻¹ : ℝ)) fun y => (e1 y y.2).trans_le
          (mul_le_of_le_one_right (mul_nonneg (inv_pos.2 c0).le (pow_pos (quadratic_form_det_positive (linear_poly_eval h y.2) s1) b).le)
            (pow_le_one₀ (weight_positive_phragmen_lindelof_decay y.2).le (weight_at_most_one y.2)))⟩
  have double_poly_map : f * (fun y => smul_zero_is_zero (τ y) S ^ b / 𝒥 y ^ 1) ^ k ∈ D.tempered_analytic_functions := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).mul_mem (equivariant_function_characterization_filtered_ring_approximation.1 hf).1 ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).pow_mem m1 k)
  refine ⟨S, C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k), s1, fun y ⟨t, t0, x, m, tr⟩ => ?_⟩
  have hx := a.annihilator_is_zero.2 m
  have u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, is_fixed_point_condition D (G a t ζ) x y := fun ζ z =>
    a.pos (ζ • unit_conjugate t) (fun j => by simpa [unit_conjugate] using mul_nonneg z (t0 j)) x hx
  have e2 : ∀ ζ y, is_fixed_point_condition D (G a t ζ) x y → ‖normalized_ratio_power a t 0 (f * (fun y => smul_zero_is_zero (τ y) S ^ b / 𝒥 y ^ 1) ^ k) x ζ‖ ^ 2 =
      C₀⁻¹ ^ k * (p_adic_norm_formula D (p * k) f y ^ 2 * exists_renaming_subgroup (τ y) S ^ (b * k)) := fun ζ y v => by
    rw [normalized_ratio_power, pow_zero, div_one, trace_via_single_entries property_N hx (H.G_is_in_domain _ _ _) v, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, mul_pow, pow_right_comm,
      e1 y v.1, H.norm_sq_of_G_eq_j_times_v]
    ring
  obtain ⟨A', e', to_onnf_abbrev⟩ := H.polynomial_growth_bound_phragmen_lindelof_decay (k := 0) hx u double_poly_map
  have pair_relation_def := (norm_nonneg _).trans (unit_shift_lemma x m)
  have := pow_le_pow_left₀ (norm_nonneg _) (H.phragmen_lindelof_upper_half_plane (M := √(C₀⁻¹ ^ k * (C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k))))
    (fun ζ z => (u ζ z).elim fun _ v => (H.analyticity_of hx v double_poly_map.1).differentiableAt) to_onnf_abbrev fun s => Real.le_sqrt_of_sq_le (by
      have v := H.eigenvector_property_of_scaled_map a t hx s
      have := (quadratic_form_det_positive (linear_poly_eval h hx) s1).le
      rw [e2 _ _ v, s2 x m _ _ _ v]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ H.weight_function_nonneg_phragmen_lindelof_decay (matrix_right_inverse x m _ _ _ v) 2) (pow_le_pow_left₀ this
        ((re_le_norm (exists_renaming_subgroup (τ x) S : ℝ)).trans ((matrix_left_inverse ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (unit_shift_lemma x m)) c) a0))) _) (by positivity) (sq_nonneg C)) (by positivity))) 2
  rw [Real.sq_sqrt (by positivity), e2 I y tr] at this
  exact le_of_mul_le_mul_left this (by positivity)

omit h coefficient_true_branch
theorem property_C_monotone (mul_e2_eq_self : matrix_quadratic_form_bounds.divisibility_base_property) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (red : self_referential_property) (sg : def_finite_stratification) (up : group_action_theta_compatibility) : twist_bound_statement := fun g => (compatible_structure_canonical_family mul_e2_eq_self gamma_existence_2 g).imp fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h coefficient_true_branch => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      log_ratio_bounded h coefficient_true_branch L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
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
    _ = _ := by rw [← e y (X_in_W_level_set m)]; ring⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
