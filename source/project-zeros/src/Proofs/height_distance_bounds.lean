module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction
public import Proofs.diophantine_sieve_bounds
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

theorem dist_preservation_under_scaling {Γ : Type} (Z : product_finite_type → Γ) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3) :
    dist (t • D.field_access Z) (S.res.field_map y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  change dist (t • S.res.field_map (kernel_quotient_path_construction w.W Z)) _ ≤ 3
  rw [← S.res.commutes_with_smul t, dist_comm]
  exact (S.res.dist_nonexpanding_under _ _).trans hy

theorem eq_res_evaluation : D.def_height_bounds_and_constructions_2 = S.res.scaled_section_scaled_section_coefficient_bounds D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal := rfl

theorem three_times_le_err : 3 * norm_from_origin (S.res.field_specialization_construction D.cur.D.mk_step_function_data) ≤ D.cur.err := by
  rw [S.res.specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.mk_step_function_data (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.orbit_stabilizer_counting

theorem T_pow_60_le_k_height_and_distance_bounds : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem sum_b_eq_product :
    ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.b (some (.inr D.theta_automorphic_forms.j), τ')) = D.theta_automorphic_forms.scaled_power_matrix * D.def_height_bounds_and_constructions_5 := by
  have hA : 0 ≤ D.theta_automorphic_forms.scaled_power_matrix := g.beta_pos_x.le.trans D.theta_automorphic_forms.beta_le_complexity
  simp only [additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.eval_scaled_by_constant D.theta_automorphic_forms hA, lattice_search_data.def_height_bounds_and_constructions_5, Finset.mul_sum]

theorem linear_lower_bound_for_large_t (t : ℝ≥0) (ht : D.hi ≤ t) :
    D.theta_automorphic_forms.scaled_power_matrix * (t * D.def_height_bounds_and_constructions_5) + D.theta_automorphic_forms.D₁ ≤ D.theta_automorphic_forms.step_infimum_submodule t ∅ := by
  rw [additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.counting_function_formula D.theta_automorphic_forms D.shift_join ht, D.sum_b_eq_product]
  exact le_of_eq (by ring)

variable {D}

theorem t_minus_o_le_height_diff (t : ℝ≥0) (height_eq_one_when_in_ring : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.def_height_bounds_and_constructions_5 - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • D.field_access D.Y) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.sup_value := by
  have hβ : 0 < g.β := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_poly_coeff_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le hβ D.theta_automorphic_forms.beta_le_complexity
  have val_eq_one_2 : (1 : ℝ) ≤ t := by exact_mod_cast height_eq_one_when_in_ring
  have hY : uniform_random_variable D.Y := D.theta_automorphic_forms.proper_action_2 (.inr ())
  obtain ⟨y, hyI, h_directed, hyg⟩ := D.cur.h_approximation_bound_3 (t : ℝ) val_eq_one_2 ht' (vec_mod_q w.D (reindexed_Q (.inr ())))
    (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.card_fintype_exp_bound valuation_subring_integral.le (D.theta_automorphic_forms.h_galois_bound_3 (.inr ())).2) D.Y hY
    (fun x => lift_vec_to_O (w.basis_poly_term 1) x)
    (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.outer_measure_empty_le_r (fun o h => h rfl) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have det_bound_divisibility : (tocomputable_with_exp_bound !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [tocomputable_with_exp_bound, Matrix.det_fin_two]
  have hF : toF (tocomputable_with_exp_bound !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      matrix_from_fin3 (OnePoint.infty : OnePoint L) := by
    rw [infinity_maps_to_symplectic_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp [tocomputable_with_exp_bound, toF]
  have hgx : (tocomputable_with_exp_bound !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      matrix_from_fin3 (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    rw [infinity_maps_to_symplectic_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp [tocomputable_with_exp_bound]
  have hc := S.res.field_volume_difference_bound D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal det_bound_divisibility hgx hyI
    (D.dist_preservation_under_scaling D.Y t y h_directed)
  rw [hF, Real.coe_toNNReal _ h_poly_coeff_nonneg.le] at hc
  rw [eq_res_evaluation]
  unfold lattice_search_data.o
  exact additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.diophantine_approximation_bound_field_sieve_quadratic_bounds hβ (by linarith) D.T_pow_60_le_k_height_and_distance_bounds D.theta_automorphic_forms.beta_le_complexity D.cur.bound_N_times_T_inv hyg
    D.cur.error_bound_ratio D.three_times_le_err (D.linear_lower_bound_for_large_t t ht) hc

theorem height_upper_bound_zero (t : ℝ≥0) (height_eq_one_when_in_ring : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.def_height_bounds_and_constructions_5 - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.field_access D.theta_automorphic_forms.X) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.sup_value := by
  have hβ : 0 < g.β := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_poly_coeff_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le hβ D.theta_automorphic_forms.beta_le_complexity
  have val_eq_one_2 : (1 : ℝ) ≤ t := by exact_mod_cast height_eq_one_when_in_ring
  have hX : uniform_random_variable D.theta_automorphic_forms.X := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E := D.theta_automorphic_forms.X)
    (E' := fun o => (D.theta_automorphic_forms.T₀ o, D.theta_automorphic_forms.T₁ o)) D.theta_automorphic_forms.unit_interval_measure
  have hu : ∀ v, D.theta_automorphic_forms.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.h_cn_range v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_directed, hyg⟩ := D.cur.house_log_bound 0 hu hh (t : ℝ) val_eq_one_2 ht' (vec_mod_q w.D N)
    (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.card_fintype_exp_bound valuation_subring_integral.le D.theta_automorphic_forms.h_galois_bound_4.2) D.theta_automorphic_forms.X hX (fun x => lift_vec_to_O (w.basis_poly_term 1) x)
    (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.outer_measure_empty_le_r (fun o h => h (by simp [structured_data.V]))
      (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have det_bound_divisibility : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • (0 : 𝓞 L))).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two_of]
  have hgx : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • (0 : 𝓞 L))).map p.1.ι =
      matrix_from_fin3 ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3]
  have hc := S.res.field_volume_difference_bound D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal det_bound_divisibility hgx hyI
    (D.dist_preservation_under_scaling D.theta_automorphic_forms.X t y h_directed)
  rw [Real.coe_toNNReal _ h_poly_coeff_nonneg.le] at hc
  rw [eq_res_evaluation]
  unfold lattice_search_data.o
  exact additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.diophantine_approximation_bound_field_sieve_quadratic_bounds hβ (by linarith) D.T_pow_60_le_k_height_and_distance_bounds D.theta_automorphic_forms.beta_le_complexity D.cur.bound_N_times_T_inv hyg
    D.cur.error_bound_ratio D.three_times_le_err (D.linear_lower_bound_for_large_t t ht) hc

end lattice_search_data

end spectral_character_approximation.lattice_approximation_and_height_bounds
