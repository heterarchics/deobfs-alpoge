module
public import Proofs.field_sieve_constructions
public import Proofs.coordinate_exceptional_measure_bound
public import Proofs.integral_sum_decomp
public import Proofs.residual_pairing_preservation
public import Proofs.field_element_orthogonality
public import Proofs.z_function_integrability
public import Proofs.reduction_map_commutes
public import Proofs.reduction_map_monotonicity
public import Proofs.field_volume_ratio_bound
public import Proofs.inner_product_identities
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace matrix_step_function_data_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {p : place_type_measure_minkowski_constructions L}
  (D : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p)

theorem log_bound_polynomial {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ analytic_approx
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos valuation_subring_integral
  push_cast at h3
  nlinarith

theorem geodesic_distance_lower_bound_log_and_geodesic_bounds (x : OnePoint (algebraic_closure_zmod p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = matrix_from_fin3 x) {Γ : Type} (Z : product_finite_type → Γ) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : is_step_function_matrix_step_filtration_foundations y (field_degree_bound_field_galois_approximation sc g)) (hdy : dist y (D.lo.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3)
    (cl_plus_aj_bound : D.cur.k * (D.lo * D.theta_automorphic_forms.scaled_power_matrix * m) - 2 * D.cur.err ≤
      D.cur.D.mk_step_function_data.local_energy_density (toF g₀) y (field_degree_bound_field_galois_approximation sc g))
    (hOr : (w.res p).integrated D.cur.D.mk_step_function_data x (2 * field_degree_bound_field_galois_approximation sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension x (t • D.field_access Z) D.def_height_bounds_and_constructions_2 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.c_ge_1000
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ g.β := by
    obtain ⟨-, -, h_bound_122, -⟩ := D.beta_T_bounds.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_key_result_3 : g.β ≤ D.theta_automorphic_forms.scaled_power_matrix := D.theta_automorphic_forms.beta_le_complexity
  have h_sup_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := by linarith
  have h_lo_le_one : 1 ≤ D.lo := one_le_exp_beta.trans D.lower_endpoint_bound
  have h_lo_nonneg_2 : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.field_access Z) ((w.res p).field_map y) ≤ 3 := by
    have hF : D.field_access Z = (w.res p).field_map (kernel_quotient_path_construction w.W Z) := (projection_commutes_with_local_section w.tomasking_structure p one_point_weighted_sum_probabilistic_independence_bounds).symm
    rw [hF, ← reduction_data_field_valuation_galois.commutes_with_smul]
    exact ((w.res p).dist_nonexpanding_under _ _).trans (by rw [dist_comm]; exact hdy)
  have extended_node_to_base := reduction_data_field_valuation_galois.field_transformed_volume_bound (Z := w.res p) D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal hg₀ hgx hy hw
    (le_refl (2 * field_degree_bound_field_galois_approximation sc g)) hOr
  have aux_result : 6 * norm_from_origin ((w.res p).field_specialization_construction D.cur.D.mk_step_function_data) ≤ 2 * D.cur.err := by
    rw [(w.res p).specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.mk_step_function_data (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.orbit_stabilizer_counting]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_sup_nonneg
  have h_sum_bound_3 : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) := by
    have h_bound_86 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have beta_ne_zero : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← h_bound_86]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [matrix_step_function_data_structure.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have h3 := D.cur.bound_N_times_T_inv
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have reduction_coordinate_height_dichotomy : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have consistency_condition_masking : ((D.theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ≥0) : ℝ) = D.theta_automorphic_forms.scaled_power_matrix := Real.coe_toNNReal _ h_sup_nonneg.le
  have h_log_ratio : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ h_lo_nonneg_2.le
  have log_bound_8 : D.lo * m - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension x (D.lo.toNNReal • D.field_access Z) D.def_height_bounds_and_constructions_2 := by
    refine le_trans ?_ extended_node_to_base
    rw [consistency_condition_masking, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) = D.cur.k * (D.lo * D.theta_automorphic_forms.scaled_power_matrix * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_lo_def
  have h_pos_14 : 0 < lo' := by rw [← NNReal.coe_pos, h_log_ratio]; exact h_lo_nonneg_2
  set s : ℝ≥0 := t / lo' with h_sigma_over_sqrt_m
  have hs1 : s ≤ 1 := by
    rw [h_sigma_over_sqrt_m, div_le_one h_pos_14, ← NNReal.coe_le_coe, h_log_ratio]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_pos_14.ne'
  have hcc := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_continuous D.def_height_bounds_and_constructions_2 x 0 (lo' • D.field_access Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [normed_smul_metric_space.inner_product_identities.geodesic_from_zero _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_log_ratio, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_s1_ne_zero : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [matrix_step_function_data_structure.o]; have := g.beta_pos_x; positivity
  have hm := mul_le_mul_of_nonneg_left log_bound_8 hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have eval_rename_sum_inr_eq_aeval_map : s * D.o ≤ D.o := mul_le_of_le_one_left hE h_s1_ne_zero
  have bounded_rational_projection_from_linear_map : (1 - (s : ℝ)) * 0 + s * martingale_type_via_monotone_linear_growth.lipschitz_extension x (lo' • D.field_access Z) D.def_height_bounds_and_constructions_2 = s * martingale_type_via_monotone_linear_growth.lipschitz_extension x (lo' • D.field_access Z) D.def_height_bounds_and_constructions_2 := by ring
  rw [bounded_rational_projection_from_linear_map] at hcc
  linarith

theorem scaled_bound_for_vertex_map (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.extended_sum_with_sigma - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (D.def_height_bounds_and_constructions_3 v) (t • D.field_access fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o)) D.def_height_bounds_and_constructions_2 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.c_ge_1000
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ g.β := by
    obtain ⟨-, -, h_bound_122, -⟩ := D.beta_T_bounds.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have h_lo_le_one : 1 ≤ D.lo := one_le_exp_beta.trans D.lower_endpoint_bound
  have h_beta_sq_le_lo : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.times_exp_le_beta_T_sq
  have h_obtained_3 : measurable_wrt (w.twisted_module_map 1 (D.theta_automorphic_forms.U (.inr D.theta_automorphic_forms.j))) D.theta_automorphic_forms.T₁ := fun o o' h => by
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map]; rw [D.theta_automorphic_forms.measurable_on_inr D.theta_automorphic_forms.j o o' h]
  obtain ⟨field_element_orthogonality, _, _, effective_transfer_property_holds⟩ := orthogonality_scaled_bound.field_element_orthogonality_existence w p D.theta_automorphic_forms.X D.theta_automorphic_forms.T₀ D.theta_automorphic_forms.T₁ D.theta_automorphic_forms.unit_interval_measure D.theta_automorphic_forms.h_galois_bound_4.2
    D.theta_automorphic_forms.card_le_exp_t_2 D.theta_automorphic_forms.card_le_exp_t (w.twisted_module_map 1 (D.theta_automorphic_forms.U (.inr D.theta_automorphic_forms.j))) h_obtained_3
  have h_mem_z : uniform_random_variable (fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o)) := (effective_transfer_property_holds (D.ul v)).1
  have hcard : (Fintype.card (vec_mod_q w.D N × witt_vector_root_data) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_det_nonzero : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos valuation_bound_submodule_2 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.theta_automorphic_forms.h_galois_bound_4.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_det_nonzero D.theta_automorphic_forms.card_le_exp_t_2 (by positivity) (Real.exp_pos _).le
  have nonvanishing_log_representation := log_bound_polynomial hT (NumberField.house_nonneg _) (D.house_bound_by_infinite_places_place_valuation_product_bounds v)
  have hκ : probability_x (fun o => (fun z : vec_mod_q w.D N × witt_vector_root_data => lift_vec_to_O (w.basis_poly_term 1) z.1) (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o) ≠
      D.theta_automorphic_forms.V none o + D.ul v * D.theta_automorphic_forms.V (some (.inr D.theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ := field_sieve_coordinate_exceptional_measure.mod_p_real D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      measurable_wrt (D.theta_automorphic_forms.U γ) fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.theta_automorphic_forms.measurable_inl_x a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, h_directed, hyc⟩ := D.cur.house_log_bound (D.ul v) (D.off v) nonvanishing_log_representation D.lo h_lo_le_one h_beta_sq_le_lo (vec_mod_q w.D N × witt_vector_root_data) hcard
    _ h_mem_z (fun z => lift_vec_to_O (w.basis_poly_term 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [field_sieve_integrability_sum_decomposition.sum_over_inl_univ D] at hyc
  have hg₀ : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • D.ul v)).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two_of]
  have hgx : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • D.ul v)).map p.1.ι = matrix_from_fin3 (D.def_height_bounds_and_constructions_3 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3, matrix_step_function_data_structure.def_height_bounds_and_constructions_3]
  exact D.geodesic_distance_lower_bound_log_and_geodesic_bounds (D.def_height_bounds_and_constructions_3 v) _ hg₀ hgx _ h_mem_z.1 D.extended_sum_with_sigma y hyI h_directed hyc (D.ord v _) t ht

theorem ergodic_avg_zero (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.base_sum_none - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.field_access D.theta_automorphic_forms.X) D.def_height_bounds_and_constructions_2 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.c_ge_1000
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ g.β := by
    obtain ⟨-, -, h_bound_122, -⟩ := D.beta_T_bounds.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have h_lo_le_one : 1 ≤ D.lo := one_le_exp_beta.trans D.lower_endpoint_bound
  have h_beta_sq_le_lo : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.times_exp_le_beta_T_sq
  obtain ⟨hX, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 D.theta_automorphic_forms.unit_interval_measure
  have hcard : (Fintype.card (vec_mod_q w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_det_nonzero : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos valuation_bound_submodule_2 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.theta_automorphic_forms.h_galois_bound_4.2
    exact h_det_nonzero.trans (Real.exp_le_exp.2 (by linarith))
  have nonvanishing_log_representation := log_bound_polynomial hT (NumberField.house_nonneg _) (D.house_bound_by_infinite_places_place_valuation_product_bounds D.c₀)
  have hκ : probability_x (fun o => (fun z : vec_mod_q w.D N => lift_vec_to_O (w.basis_poly_term 1) z) (D.theta_automorphic_forms.X o) ≠
      D.theta_automorphic_forms.V none o + D.ul D.c₀ * D.theta_automorphic_forms.V (some (.inr D.theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [modular_update_probability.prob_of_false (fun o h => h (by simp [D.ul_c0_eq_zero, structured_data.V, main_construction_data_additive_combinatorics_sieve.twisted_module_map]))]
    positivity
  obtain ⟨y, hyI, h_directed, hyc⟩ := D.cur.house_log_bound (D.ul D.c₀) (D.off D.c₀) nonvanishing_log_representation D.lo h_lo_le_one h_beta_sq_le_lo (vec_mod_q w.D N) hcard
    D.theta_automorphic_forms.X hX (fun z => lift_vec_to_O (w.basis_poly_term 1) z) hκ ∅ (by simp) (by simp)
  rw [field_sieve_integrability_sum_decomposition.measure_empty_set D] at hyc
  have existence_special_eigenvector : D.def_height_bounds_and_constructions_3 D.c₀ = ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by simp [matrix_step_function_data_structure.def_height_bounds_and_constructions_3, D.ul_c0_eq_zero]
  have hg₀ : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • D.ul D.c₀)).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two_of]
  have hgx : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • D.ul D.c₀)).map p.1.ι = matrix_from_fin3 ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    rw [← existence_special_eigenvector]; ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3, matrix_step_function_data_structure.def_height_bounds_and_constructions_3]
  have hOr : (w.res p).integrated D.cur.D.mk_step_function_data (D.def_height_bounds_and_constructions_3 D.c₀) (2 * field_degree_bound_field_galois_approximation sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [existence_special_eigenvector] at hOr
  exact D.geodesic_distance_lower_bound_log_and_geodesic_bounds _ _ hg₀ hgx D.theta_automorphic_forms.X hX.1 D.base_sum_none y hyI h_directed hyc hOr t ht

end matrix_step_function_data_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds
