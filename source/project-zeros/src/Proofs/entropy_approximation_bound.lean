module

public import Proofs.diophantine_approximation_stability
public import Proofs.energy_residual_bounds
public import Proofs.sieve_error_bound_5
public import Proofs.approximation_error_bound_10
public import Proofs.operator_norm_and_concentration
public import Proofs.sum_preservation_bounds
public import Proofs.independence_factorization
public import Proofs.independent_family_props
public import Proofs.uniform_random_var_equiv
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem entropy_approximation_bound_entropy_sieve_approximation : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (E.P ^ r))
      (H : ∀ i, product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X)) ≤
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := sieve_error_and_function_space_bounds.sieve_error_small_for_large_c (L := L) κ (2 * k + 2 * κ + 4)
  obtain ⟨c₂, h₂⟩ := approximation_error_bound.approximation_error_bound_approximation_error_bound_4 (L := L) κ (k + κ + 2)
  obtain ⟨c₃, h₃⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc depth_bound_hypothesis htop hU
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r b q X D H hι hr hb depth_bound_hypothesis htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b q X D H hι hr hb depth_bound_hypothesis htop hU
  have left_kernel_of_one_minus_eps : uniform_random_variable (fun ω (i : ι) => X i ω) :=
    (show uniform_random_variable (shifted_pair (fun ω (i : ι) => X i ω) (shifted_pair (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω)))
      from hU).fst_2
  have h_not_in_ideal_3 : ∀ i, uniform_random_variable (X i) := fun i => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X)).1 left_kernel_of_one_minus_eps).1 i
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m c q X hι hc h_not_in_ideal_3
  have h_main_2 : ∀ {a : bounded_measurable_function L} {qq : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m a qq → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf.2.2.2.1⟩
  haveI := E.w.toExt.is_dense_field_ext
  have h_ae_linear : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun ω (i : ι) => X i ω) (fun ω (i : ι) => D i ω) :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.indep_2 hU).mono (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self _)
      (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_left _ _)
  have hfy : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (fun ω (i : ι) => X i ω) (E.product_construction_diophantine_approximation_main_10 b q X) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (h_main_2 (hb i)) (hb i).2.2.2.2 (h_not_in_ideal_3 i)).mono (fun o o' h => congrFun h i)
  have hfx : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (fun ω (i : ι) => X i ω) (E.product_construction_diophantine_approximation_main_10 c q X) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (h_main_2 (hc i)) (hc i).2.2.2.2 (h_not_in_ideal_3 i)).mono (fun o o' h => congrFun h i)
  have hy0 : inner_product_form (E.product_construction_diophantine_approximation_main_10 b q X) (kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω)) = 0 := (indep_conditional_expectation_orthogonality h_ae_linear hfy).2
  have hx0 : inner_product_form (E.product_construction_diophantine_approximation_main_10 c q X) (kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω)) = 0 := (indep_conditional_expectation_orthogonality h_ae_linear hfx).2
  set y := E.product_construction_diophantine_approximation_main_10 b q X with h_y_def_2
  set x := E.product_construction_diophantine_approximation_main_10 c q X with h_x_def
  set F := kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω) with h_theta_zero_linear
  have term_vyzblb := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S y F
  have h_norm_sq_bound_9 := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S F x
  rw [hy0] at term_vyzblb
  rw [inner_symm_normed_cone_structure F x, hx0] at h_norm_sq_bound_9
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_z_nonneg.ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have e2_intertwining : (E.Z ^ (2 * k + 2 * κ + 4))⁻¹ = e ^ 2 := by
    rw [he, show 2 * k + 2 * κ + 4 = (k + κ + 2) * 2 by ring, pow_mul, inv_pow]
  rw [e2_intertwining] at e₁
  rw [← he] at e₂
  have hd : dist (E.S.residual_map (y ⊞₂ F)) (E.S.residual_map y ⊞₂ E.S.residual_map F) ≤ 2 * e := by
    have h0 : 0 ≤ dist (E.S.residual_map (y ⊞₂ F)) (E.S.residual_map y ⊞₂ E.S.residual_map F) := dist_nonneg
    nlinarith
  have hF0 : 0 ≤ inner_product_form (E.S.residual_map F) (E.S.residual_map x) := by
    nlinarith [sq_nonneg (dist (E.S.residual_map (F ⊞₂ x)) (E.S.residual_map F ⊞₂ E.S.residual_map x))]
  have h_approx_cond_14 : dist (E.S.residual_map (y ⊞₂ F))
      (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤ e :=
    (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _).trans e₂
  have hw : norm_from_origin (E.S.residual_map x) ≤ E.Z ^ (κ + 1) := by rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm]; exact e₃
  have hw0 : 0 ≤ norm_from_origin (E.S.residual_map x) := dist_nonneg
  have i_two_ge_one := additive_pairing (E.S.residual_map x) (E.S.residual_map y) (E.S.residual_map F)
  have alpha_plus_three_le_two_pow_i_two := (abs_le.1 (cross_inner_product_approx (E.S.residual_map x) (E.S.residual_map y ⊞₂ E.S.residual_map F) (E.S.residual_map (y ⊞₂ F)))).2
  have index_type_d_lower_bound_one := (abs_le.1 (cross_inner_product_approx (E.S.residual_map x) (E.S.residual_map (y ⊞₂ F))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)))).2
  rw [dist_comm] at alpha_plus_three_le_two_pow_i_two
  rw [inner_symm_normed_cone_structure (E.S.residual_map x), inner_symm_normed_cone_structure (E.S.residual_map x), inner_symm_normed_cone_structure (E.S.residual_map x)] at i_two_ge_one
  rw [inner_symm_normed_cone_structure (E.S.residual_map x), inner_symm_normed_cone_structure (E.S.residual_map x)] at alpha_plus_three_le_two_pow_i_two index_type_d_lower_bound_one
  have hm1 : norm_from_origin (E.S.residual_map x) * dist (E.S.residual_map (y ⊞₂ F)) (E.S.residual_map y ⊞₂ E.S.residual_map F) ≤ E.Z ^ (κ + 1) * (2 * e) :=
    mul_le_mul hw hd dist_nonneg (by positivity)
  have exponential_inverse_for_level_two : norm_from_origin (E.S.residual_map x) * dist (E.S.residual_map (y ⊞₂ F))
      (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤
      E.Z ^ (κ + 1) * e := mul_le_mul hw h_approx_cond_14 dist_nonneg (by positivity)
  have h_comap_ker : E.Z ^ (κ + 1) * e = (E.Z ^ (k + 1))⁻¹ := by
    rw [he, show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add E.Z (κ + 1) (k + 1)]
    have : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZne
    field_simp
  have h_set_eq_2 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos h_z_nonneg k)
  have h_char_eval : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  nlinarith

end spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation

end

