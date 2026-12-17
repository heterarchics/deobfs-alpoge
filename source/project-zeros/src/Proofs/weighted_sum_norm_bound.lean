module

public import Proofs.weighted_sum_truncation
public import Proofs.norm_recurrence_modular_split
public import Proofs.sum_distance_bounds_2
public import Proofs.elliptic_curve_uniform_bound
public import Proofs.convex_sum_pairing_bounds
public import Proofs.measure_convolution_sieve
public import Proofs.galois_discrepancy_bound
public import Proofs.galois_sum_bounds
public import Proofs.norm_triangle_sieve
public import Proofs.lattice_projection_approximation
public import Proofs.step_function_norm_bounds
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.weighted_sum_norm_and_distance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem product_metric_triangle {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  have key : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact key _

theorem telescoping_nnreal_bound {σ : ℕ → ℝ} {r : ℕ} (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) :
    ∑ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) ≤ σ 0 := by
  have h1 : ∀ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) = σ j - σ (j + 1) := fun j _ =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ j)))
  have h2 : ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) = σ 0 - σ r := Finset.sum_range_sub' σ r
  rw [Finset.sum_congr rfl h1, h2, hr r le_rfl]
  linarith

theorem discrepancy_bound_2 (E : main_structure_spectral_character_approximation L) {σ : ℕ → ℝ} {r m q : ℕ} [NeZero q] {X : product_finite_type → vec_mod_q E.w.D q} (hX : uniform_random_variable X)
    (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) (hq : is_admissible_packing E.w E.sc m q) :
    norm_from_origin (E.weighted_sum_motive σ r X) ≤ σ 0 * Real.sqrt E.sc.T := by
  unfold main_structure_spectral_character_approximation.weighted_sum_motive
  refine (additive_combinatorics_sieve.Field.field_galois_approximation.norm_triangle_and_sieve_bound.subadditivity_of_weight E.w _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, norm_from_origin ((σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * Real.sqrt E.sc.T := by
    intro j _
    rw [entropy_decomposition_determinant.normed_smul_metric_space.norm_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (additive_combinatorics_sieve.Field.field_galois_approximation.galois_discrepancy_bounds.single_map_norm_bound E.w hX
      (fun x => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (lift_vec_to_O (E.w.basis_poly_term 1) x)) hq.2) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (telescoping_nnreal_bound hσ hr) (Real.sqrt_nonneg _)

theorem weighted_sum_distance_bound_weighted_sum_norm_and_distance_bounds (E : main_structure_spectral_character_approximation L) {σ : ℕ → ℝ} {r q q' : ℕ} [NeZero q] [NeZero q'] {X : product_finite_type → vec_mod_q E.w.D q}
    {X' : product_finite_type → vec_mod_q E.w.D q'} (hX : uniform_random_variable X) (hX' : uniform_random_variable X') (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0)
    {x F : ℝ} (hx : probability_x (fun o => E.w.twisted_module_map 1 X o ≠ E.w.twisted_module_map 1 X' o) ≤ x) (hx2 : x ≤ 1 / 2)
    (hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ F) :
    dist (E.weighted_sum_motive σ r X) (E.weighted_sum_motive σ r X') ≤ σ 0 * (2 * entropy_growth_bound x F) := by
  unfold main_structure_spectral_character_approximation.weighted_sum_motive
  refine (product_metric_triangle _ _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X))
      ((σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X')) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * (2 * entropy_growth_bound x F) := by
    intro j hj
    haveI : NeZero (E.P ^ (j + 1)) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ (j + 1)))) ≤ F := by
      rw [E.w.card_finite_type_eq_q_pow]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hj' : ((j : ℝ) + 1) ≤ r := by exact_mod_cast Finset.mem_range.1 hj
      have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hj' (mul_nonneg (Nat.cast_nonneg (Fintype.card E.w.D)) hl)
      linarith
    refine local_zeta_distance_bound E.w.W
      (hX.1.comp (fun x => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (lift_vec_to_O (E.w.basis_poly_term 1) x)))
      (hX'.1.comp (fun x => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (lift_vec_to_O (E.w.basis_poly_term 1) x))) ?_ hx2 hc
    refine le_trans (additive_combinatorics_sieve.monotone_additive_combinatorics_sieve_4 (B := fun o => E.w.twisted_module_map 1 X o ≠ E.w.twisted_module_map 1 X' o) fun o h he => h ?_) hx
    show basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (E.w.twisted_module_map 1 X o) = basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (E.w.twisted_module_map 1 X' o)
    rw [he]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ 2 * entropy_growth_bound x F := by unfold entropy_growth_bound; positivity
  exact mul_le_mul_of_nonneg_right (telescoping_nnreal_bound hσ hr) h0

theorem approximation_error_decay : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'] (a : bounded_measurable_function L) (σ : ℕ → ℝ) (X : product_finite_type → vec_mod_q E.w.D q)
      (X' : product_finite_type → vec_mod_q E.w.D q'), E.parameter_size_constraints_complexity_degree_bounds m a q → E.parameter_size_constraints_complexity_degree_bounds m a q' → uniform_random_variable X → uniform_random_variable X' → (r : ℝ) ≤ E.Z →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      probability_x (fun o => E.w.twisted_module_map 1 X o ≠ E.w.twisted_module_map 1 X' o) ≤ (E.Υ : ℝ)⁻¹ →
      |E.S.b (E.ℛ.sieve_map_definition a q X) (E.S.base_point (E.weighted_sum_motive σ r X)) - E.S.b (E.ℛ.sieve_map_definition a q' X') (E.S.base_point (E.weighted_sum_motive σ r X'))| ≤
        E.g.β * (E.Z ^ (k + 1))⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := spectral_character_approximation.equidistribution_approximation_bounds.sqrt_scale_approximation (L := L)
  refine ⟨max c₀ (k + 40), ?_⟩
  intro E hE m r q q' _ _ a σ X X' h_good_regime param_size_bound hX hX' h_lin_indep_3 hσ sigma_fixes_beta sigma_inr_eq_sum hpr
  have hc : k + 40 ≤ E.nat_matrix_to_real := le_trans (le_max_right _ _) hE.1
  have hT : 100 ≤ E.sc.T := E.sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < E.sc.T := by linarith
  have analytic_approx : 1 ≤ E.sc.T := by linarith
  have jac_det_field : 1 ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have hZT : E.Z ^ (k + 2) ≤ E.sc.T :=
    (pow_le_pow_right₀ jac_det_field (by omega : k + 2 ≤ max c₀ (k + 40))).trans hE.2.1
  have h_le_to_nat : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega : k + 2 ≠ 0)).trans hZT
  obtain ⟨⟨⟨he, term_dkpmwk⟩, hW⟩, _⟩ := E.beta_T_bounds
  obtain ⟨_, _, h_bound_122, term_rcuemq, _⟩ := hW
  have one_le_exp_beta : 1 ≤ E.g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_ne_zero : 0 < E.g.β := by linarith
  have h_product_ge_one : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have extension_defect : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := le_self_pow₀ h_product_ge_one (by omega)
  have threshold_bound_indexing_construction : E.sc.T ^ 40 ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real :=
    (pow_le_pow_right₀ analytic_approx (by omega : 40 ≤ E.nat_matrix_to_real)).trans (pow_le_pow_left₀ valuation_subring_integral.le (by nlinarith) _)
  have beta_t_power_bound : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ (E.Υ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := one_le_pow₀ h_product_ge_one
    have h2 := E.sc_lo_sq_bound
    have h3 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by simp [main_structure_spectral_character_approximation.Υ, main_structure_spectral_character_approximation.P]
    have h4 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real * (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo * E.sc.lo :=
      mul_le_mul term_rcuemq term_rcuemq (by positivity) (by linarith)
    rw [h3]
    nlinarith
  have h_beta_le_upsilon : 2 * E.g.β ≤ (E.Υ : ℝ) := by nlinarith
  have h_inv_bound_5 : (E.Υ : ℝ)⁻¹ ≤ E.sc.τ / 2 := by
    calc (E.Υ : ℝ)⁻¹ ≤ (2 * E.g.β)⁻¹ := inv_anti₀ (by positivity) h_beta_le_upsilon
      _ = E.g.β⁻¹ / 2 := by ring
      _ ≤ E.sc.τ / 2 := by linarith
  have inv_up_bound : (E.Υ : ℝ)⁻¹ ≤ (E.sc.T ^ 40)⁻¹ := inv_anti₀ (by positivity) (threshold_bound_indexing_construction.trans beta_t_power_bound)
  have h_upsilon_nonneg : (0 : ℝ) ≤ (E.Υ : ℝ)⁻¹ := by positivity
  have upsilon_sq_pos : (E.Υ : ℝ)⁻¹ ≤ 1 / 2 := by
    have h_bound_86 : (2 : ℝ) ≤ E.sc.T ^ 40 := by
      have := le_self_pow₀ analytic_approx (by norm_num : 40 ≠ 0)
      linarith
    refine inv_up_bound.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_bound_86
  have h_sigma_exists : 0 ≤ σ 0 := by
    have := hσ (Nat.zero_le r)
    rw [sigma_inr_eq_sum r le_rfl] at this
    exact this
  have sigma_zero_bound : σ 0 ≤ E.g.β * E.Z := sigma_fixes_beta 0
  have h_main_2 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  have hy : dist (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition a q' X') ≤ E.sc.e * E.sc.T ^ 2 :=
    E.ℛ.dist_eT_sq (by omega) h_main_2 h_good_regime.2.2.2.2 param_size_bound.2.2.2.2 hX hX' (hpr.trans h_inv_bound_5)
  have hy2 : dist (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition a q' X') ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
    hy.trans (mul_le_mul_of_nonneg_right he (by positivity))
  obtain ⟨z', h_z_prime, h_z_prime_2⟩ := hc₀ E (hE.mono (le_max_left _ _)) m q' a X' param_size_bound hX'
  have h_omega1_norm_le : norm_from_origin z' ≤ Real.sqrt E.sc.T :=
    lattice_element_bounds_and_evaluations.bound_implies_norm_leq E.w.W.mass (Real.sqrt_nonneg _) h_z_prime
  have hsq : Real.sqrt E.sc.T ≤ E.sc.T := by
    calc Real.sqrt E.sc.T ≤ Real.sqrt (E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq valuation_subring_integral.le
  have h_three_over_s : (E.sc.T ^ 3)⁻¹ ≤ E.sc.T := by
    have : (1 : ℝ) ≤ E.sc.T ^ 3 := one_le_pow₀ analytic_approx
    calc (E.sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ E.sc.T := analytic_approx
  have h_pow_le_iff : norm_from_origin (E.ℛ.sieve_map_definition a q' X') ≤ 2 * E.sc.T := by
    have h1 : norm_from_origin (E.ℛ.sieve_map_definition a q' X') ≤ dist (E.ℛ.sieve_map_definition a q' X') z' + norm_from_origin z' := by
      show dist _ 0 ≤ dist _ z' + dist z' 0
      exact dist_triangle _ _ _
    linarith
  have quadratic_form_real_part_nonnegativity : E.S.pair_equiv_fin_mul.lub_value (E.S.base_point (E.weighted_sum_motive σ r X)) = 0 := additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.projection_kills_element E.S.pair_equiv_fin_mul _
  have h_nonneg_cast : E.S.pair_equiv_fin_mul.lub_value (E.S.base_point (E.weighted_sum_motive σ r X')) = 0 := additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.projection_kills_element E.S.pair_equiv_fin_mul _
  have hL := E.S.pair_equiv_fin_mul.b_lipschitz_in_y_continuous_lub_embedding_3 (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition a q' X') quadratic_form_real_part_nonnegativity
  have hR := E.S.pair_equiv_fin_mul.b_lipschitz_in_n_continuous_lub_embedding_3 (E.ℛ.sieve_map_definition a q' X') quadratic_form_real_part_nonnegativity h_nonneg_cast
  have le_mul_of_one : dist (E.S.base_point (E.weighted_sum_motive σ r X)) filtration_data_field_galois_approximation.o ≤ E.g.β * E.Z * E.sc.T := by
    refine le_trans (le_of_eq (E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm _)) ?_
    refine (step_function_structure_entropy_decomposition_determinant.le_R E.S.pair_equiv_fin_mul.sub_unit_trivial _).trans ((discrepancy_bound_2 E hX hσ sigma_inr_eq_sum h_good_regime.2.2.2.2).trans ?_)
    exact mul_le_mul sigma_zero_bound hsq (Real.sqrt_nonneg _) (by positivity)
  have log_witness_bound : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP0 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
    rw [← Real.log_pow]
    calc Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z := Real.log_le_log (by positivity) E.pow_le
      _ ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_z_nonneg
      _ ≤ E.Z := by linarith
  have h_log_nonneg_59 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.sc.T ^ 20 := by
    calc (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.Z * E.Z :=
          mul_le_mul h_lin_indep_3 log_witness_bound h_log_nonneg_59 h_z_nonneg.le
      _ ≤ E.sc.T * E.sc.T := mul_le_mul h_le_to_nat h_le_to_nat h_z_nonneg.le valuation_subring_integral.le
      _ = E.sc.T ^ 2 := by ring
      _ ≤ E.sc.T ^ 20 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have hf := additive_combinatorics_sieve.Field.field_galois_approximation.galois_sum_bounds.log_bound_for_small_x_at_T20 hT h_upsilon_nonneg inv_up_bound
  have hdn : dist (E.S.base_point (E.weighted_sum_motive σ r X)) (E.S.base_point (E.weighted_sum_motive σ r X')) ≤ E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by
    refine (additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.is_lipschitz_continuous_lub_embedding E.S.pair_equiv_fin_mul _ _).trans
      ((weighted_sum_distance_bound_weighted_sum_norm_and_distance_bounds E hX hX' hσ sigma_inr_eq_sum hpr upsilon_sq_pos hF).trans ?_)
    have h0 : 0 ≤ 2 * entropy_growth_bound (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20) := by unfold entropy_growth_bound; positivity
    calc σ 0 * (2 * entropy_growth_bound (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20)) ≤ (E.g.β * E.Z) * (2 * (2 * (E.sc.T ^ 10)⁻¹)) :=
          mul_le_mul sigma_zero_bound (by linarith) h0 (by positivity)
      _ = E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by ring
  have h_poly_coeff_nonneg : 0 < E.Z ^ (k + 1) := by positivity
  have center_support_prop : E.Z * E.Z ^ (k + 1) ≤ E.sc.T := by
    have : E.Z * E.Z ^ (k + 1) = E.Z ^ (k + 2) := by ring
    rw [this]
    exact hZT
  have cumulative_implication : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ E.nat_matrix_to_real := by
    have h5 : E.sc.T ^ 5 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx (by omega)
    have reduction_coordinate_height_dichotomy : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T :=
      mul_le_mul_of_nonneg_left center_support_prop (by positivity)
    calc 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T := reduction_coordinate_height_dichotomy
      _ = E.sc.T ^ 4 * 4 := by ring
      _ ≤ E.sc.T ^ 4 * E.sc.T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ E.nat_matrix_to_real := h5
  have t_plus_s1_ne : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ 10 := by
    have z_sub_x_ne_zero : E.sc.T ≤ E.sc.T ^ 8 := le_self_pow₀ analytic_approx (by norm_num)
    have reduction_coordinate_height_dichotomy : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T :=
      mul_le_mul_of_nonneg_left center_support_prop (by positivity)
    calc 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T := reduction_coordinate_height_dichotomy
      _ = E.sc.T ^ 2 * 32 := by ring
      _ ≤ E.sc.T ^ 2 * E.sc.T ^ 8 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 10 := by ring
  have cross_product_proportionality : 2 * dist (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition a q' X') * dist (E.S.base_point (E.weighted_sum_motive σ r X)) filtration_data_field_galois_approximation.o ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * dist (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition a q' X') * dist (E.S.base_point (E.weighted_sum_motive σ r X)) filtration_data_field_galois_approximation.o
        ≤ 2 * ((E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2) * (E.g.β * E.Z * E.sc.T) := by
          gcongr
      _ = (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := by ring
      _ ≤ (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) cumulative_implication) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  have graded_eigenvector_fixed : 2 * norm_from_origin (E.ℛ.sieve_map_definition a q' X') * dist (E.S.base_point (E.weighted_sum_motive σ r X)) (E.S.base_point (E.weighted_sum_motive σ r X')) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * norm_from_origin (E.ℛ.sieve_map_definition a q' X') * dist (E.S.base_point (E.weighted_sum_motive σ r X)) (E.S.base_point (E.weighted_sum_motive σ r X'))
        ≤ 2 * (2 * E.sc.T) * (E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹)) := by
          gcongr
      _ = (16 * E.sc.T * E.Z * E.g.β) * (E.sc.T ^ 10)⁻¹ := by ring
      _ ≤ (16 * E.sc.T * E.Z * E.g.β) * (32 * E.sc.T * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) t_plus_s1_ne) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  calc |E.S.b (E.ℛ.sieve_map_definition a q X) (E.S.base_point (E.weighted_sum_motive σ r X)) - E.S.b (E.ℛ.sieve_map_definition a q' X') (E.S.base_point (E.weighted_sum_motive σ r X'))|
      ≤ |E.S.b (E.ℛ.sieve_map_definition a q X) (E.S.base_point (E.weighted_sum_motive σ r X)) - E.S.b (E.ℛ.sieve_map_definition a q' X') (E.S.base_point (E.weighted_sum_motive σ r X))| +
        |E.S.b (E.ℛ.sieve_map_definition a q' X') (E.S.base_point (E.weighted_sum_motive σ r X)) - E.S.b (E.ℛ.sieve_map_definition a q' X') (E.S.base_point (E.weighted_sum_motive σ r X'))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * dist (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition a q' X') * dist (E.S.base_point (E.weighted_sum_motive σ r X)) filtration_data_field_galois_approximation.o +
        2 * norm_from_origin (E.ℛ.sieve_map_definition a q' X') * dist (E.S.base_point (E.weighted_sum_motive σ r X)) (E.S.base_point (E.weighted_sum_motive σ r X')) := add_le_add hL hR
    _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 + E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := add_le_add cross_product_proportionality graded_eigenvector_fixed
    _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by ring

end spectral_character_approximation.main_structure_spectral_character_approximation.weighted_sum_norm_and_distance_bounds

end
