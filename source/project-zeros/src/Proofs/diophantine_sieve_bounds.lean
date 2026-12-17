module
public import Proofs.field_sieve_constructions
public import Proofs.field_volume_ratio_bound
public import Proofs.reduction_map_commutes
public import Proofs.trunc_adjugate_symplectic
public import Proofs.unipotent_lattice_error
public import Proofs.residual_pairing_preservation
public import Proofs.rat_integral_functional
public import Proofs.independent_family_props

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem outer_measure_empty_le_r {A : product_finite_type → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : probability_x A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [probability_x, hA, hr]

theorem card_fintype_exp_bound {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (vec_mod_q D' q) : ℝ) ≤ Real.exp (2 * T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

theorem diophantine_approximation_bound_field_sieve_quadratic_bounds {K A e β T G D1 dg galois_topology_filter ci X M : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) (hK : T ^ 60 ≤ K) (hA : β ≤ A)
    (he : e ≤ β ^ 2 * T ^ 30) (cl_plus_aj_bound : K * G - 2 * e ≤ ci) (main_theorem_assembly_3 : dg ≤ K * D1 + e) (hnr : 3 * galois_topology_filter ≤ e)
    (hG : A * M + D1 ≤ G) (hc : (ci - dg - 6 * galois_topology_filter) / (K * A) ≤ X) : M - 20 * β * T ^ (-20 : ℤ) ≤ X := by
  have h_poly_coeff_nonneg : 0 < A := lt_of_lt_of_le hβ hA
  have h_t_squared : 0 < T ^ 60 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le h_t_squared hK
  have hKA : 0 < K * A := mul_pos hK0 h_poly_coeff_nonneg
  have hnum : K * A * M - 5 * e ≤ ci - dg - 6 * galois_topology_filter := by
    nlinarith [mul_le_mul_of_nonneg_left hG hK0.le]
  have h1 : T ^ (-20 : ℤ) * T ^ 60 = T ^ 40 := by
    rw [← zpow_natCast T 60, ← zpow_add₀ (ne_of_gt (by linarith)), show (-20 : ℤ) + ((60 : ℕ) : ℤ) = ((40 : ℕ) : ℤ) by norm_num,
      zpow_natCast]
  have h2 : T ^ 30 ≤ T ^ 40 := pow_le_pow_right₀ hT (by norm_num)
  have hTm : 0 ≤ T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
  have h_det_norm_lower_bound : 5 * e ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) := by
    calc 5 * e ≤ 5 * (β ^ 2 * T ^ 30) := by linarith
      _ ≤ 20 * (β ^ 2 * T ^ 40) := by
        have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
        have h7 : 0 ≤ β ^ 2 * T ^ 30 := by positivity
        linarith
      _ = 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) := by
        rw [show 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) = 20 * β ^ 2 * (T ^ (-20 : ℤ) * T ^ 60) by ring, h1]; ring
      _ ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hK hA hβ.le hK0.le) (by positivity)
  have h3 : 5 * e / (K * A) ≤ 20 * β * T ^ (-20 : ℤ) := (div_le_iff₀ hKA).2 h_det_norm_lower_bound
  have h4 : (K * A * M - 5 * e) / (K * A) = M - 5 * e / (K * A) := by
    rw [sub_div, mul_div_cancel_left₀ M hKA.ne']
  have h5 : (K * A * M - 5 * e) / (K * A) ≤ (ci - dg - 6 * galois_topology_filter) / (K * A) :=
    div_le_div_of_nonneg_right hnum hKA.le
  linarith

section valuation_pullback_relations

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)]

theorem eval_scaled_by_constant (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q) (hA : 0 ≤ theta_automorphic_forms.scaled_power_matrix) (i) :
    single_weight_integral_sum sc.n (theta_automorphic_forms.b i) = theta_automorphic_forms.scaled_power_matrix * single_weight_integral_sum sc.n (theta_automorphic_forms.a i) := by
  simp only [single_weight_integral_sum, structured_data.b, NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

theorem eval_nonneg (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ single_weight_integral_sum n a :=
  Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)

theorem counting_function_formula (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q) {lo hi t : ℝ} (h_ball_bound_2 : theta_automorphic_forms.parameter_conditions lo hi)
    (ht : hi ≤ t) :
    theta_automorphic_forms.step_infimum_submodule t ∅ = t * ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) + theta_automorphic_forms.D₁ := by
  unfold structured_data.step_infimum_submodule structured_data.D₁ integrated_difference_real
  rw [Finset.sum_empty, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ => setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  have hb : ((theta_automorphic_forms.b (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) =
      (theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ) * ((theta_automorphic_forms.a (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) := by
    simp only [structured_data.b, NNReal.coe_mul]; ring
  by_cases hd : (theta_automorphic_forms.a (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ = 0
  · simp only [hb, hd, mul_zero, zero_mul, zero_div]
  · have exists_orthogonal_nilpotent_element : min t μ = μ := min_eq_right ((h_ball_bound_2 m μ hd).2.trans ht)
    simp only [exists_orthogonal_nilpotent_element]
    exact mul_div_cancel_right₀ _ hμ0.ne'

end valuation_pullback_relations

namespace matrix_step_function_data_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {p : place_type_measure_minkowski_constructions L}
  (D : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p)

theorem dist_preserved_under_res {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3) :
    dist (t • kernel_quotient_path_construction (w.A.res p.1.P) Z) ((w.res p).field_map y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  rw [← additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.projection_commutes_with_local_section w.tomasking_structure p one_point_weighted_sum_probabilistic_independence_bounds]
  change dist (t • (w.res p).field_map (kernel_quotient_path_construction w.W Z)) _ ≤ 3
  rw [← (w.res p).commutes_with_smul t, dist_comm]
  exact (additive_combinatorics_sieve.Field.masking_structure.restriction_is_contraction w.tomasking_structure p y _).trans hy

theorem identity_field_sieve_distance_height_bounds : D.def_height_bounds_and_constructions_2 = (w.res p).scaled_section_scaled_section_coefficient_bounds D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal := rfl

theorem error_bound_triple_times : 3 * norm_from_origin ((w.res p).field_specialization_construction D.cur.D.mk_step_function_data) ≤ D.cur.err := by
  rw [(w.res p).specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.mk_step_function_data (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.orbit_stabilizer_counting

theorem T_pow_60_le_k_field_sieve_distance_height_bounds : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem sum_scoring_identity :
    ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.b (some (.inr D.theta_automorphic_forms.j), τ')) = D.theta_automorphic_forms.scaled_power_matrix * D.def_height_bounds_and_constructions_5 := by
  have hA : 0 ≤ D.theta_automorphic_forms.scaled_power_matrix := g.beta_pos_x.le.trans D.theta_automorphic_forms.beta_le_complexity
  simp only [eval_scaled_by_constant D.theta_automorphic_forms hA, matrix_step_function_data_structure.def_height_bounds_and_constructions_5, Finset.mul_sum]

theorem t_minus_o_le_height_diff (t : ℝ≥0) (height_eq_one_when_in_ring : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.def_height_bounds_and_constructions_5 - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • D.field_access D.Y) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.sup_value := by
  have hβ : 0 < g.β := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_poly_coeff_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le hβ D.theta_automorphic_forms.beta_le_complexity
  have val_eq_one_2 : (1 : ℝ) ≤ t := by exact_mod_cast height_eq_one_when_in_ring
  have hY : uniform_random_variable D.Y := D.theta_automorphic_forms.proper_action_2 (.inr ())
  obtain ⟨y, hyI, h_directed, hyg⟩ := D.cur.h_approximation_bound_3 (t : ℝ) val_eq_one_2 ht' (vec_mod_q w.D (reindexed_Q (.inr ())))
    (card_fintype_exp_bound valuation_subring_integral.le (D.theta_automorphic_forms.h_galois_bound_3 (.inr ())).2) D.Y hY (fun x => lift_vec_to_O (w.basis_poly_term 1) x)
    (outer_measure_empty_le_r (fun o h => h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have det_bound_divisibility : (tocomputable_with_exp_bound !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [tocomputable_with_exp_bound, Matrix.det_fin_two]
  have hF : toF (tocomputable_with_exp_bound !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = matrix_from_fin3 (OnePoint.infty : OnePoint L) := by
    rw [infinity_maps_to_symplectic_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp [tocomputable_with_exp_bound, toF]
  have hgx : (tocomputable_with_exp_bound !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      matrix_from_fin3 (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    rw [infinity_maps_to_symplectic_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp [tocomputable_with_exp_bound]
  have hc := (w.res p).field_volume_difference_bound D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal det_bound_divisibility hgx hyI
    (dist_preserved_under_res hY.1 t y h_directed)
  rw [hF, Real.coe_toNNReal _ h_poly_coeff_nonneg.le] at hc
  rw [identity_field_sieve_distance_height_bounds]
  have hG : D.theta_automorphic_forms.scaled_power_matrix * (t * D.def_height_bounds_and_constructions_5) + D.theta_automorphic_forms.D₁ ≤ D.theta_automorphic_forms.step_infimum_submodule t ∅ := by
    rw [counting_function_formula D.theta_automorphic_forms D.shift_join ht, D.sum_scoring_identity]; exact le_of_eq (by ring)
  unfold matrix_step_function_data_structure.o
  exact diophantine_approximation_bound_field_sieve_quadratic_bounds hβ (by linarith) D.T_pow_60_le_k_field_sieve_distance_height_bounds D.theta_automorphic_forms.beta_le_complexity D.cur.bound_N_times_T_inv hyg D.cur.error_bound_ratio D.error_bound_triple_times hG hc

theorem height_upper_bound_zero (t : ℝ≥0) (height_eq_one_when_in_ring : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.field_access D.theta_automorphic_forms.X) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.sup_value := by
  have hβ : 0 < g.β := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_poly_coeff_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le hβ D.theta_automorphic_forms.beta_le_complexity
  have val_eq_one_2 : (1 : ℝ) ≤ t := by exact_mod_cast height_eq_one_when_in_ring
  have hX : uniform_random_variable D.theta_automorphic_forms.X := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E := D.theta_automorphic_forms.X) (E' := fun o => (D.theta_automorphic_forms.T₀ o, D.theta_automorphic_forms.T₁ o)) D.theta_automorphic_forms.unit_interval_measure
  have hu : ∀ v, D.theta_automorphic_forms.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.h_cn_range v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_directed, hyg⟩ := D.cur.house_log_bound 0 hu hh (t : ℝ) val_eq_one_2 ht' (vec_mod_q w.D N)
    (card_fintype_exp_bound valuation_subring_integral.le D.theta_automorphic_forms.h_galois_bound_4.2) D.theta_automorphic_forms.X hX (fun x => lift_vec_to_O (w.basis_poly_term 1) x)
    (outer_measure_empty_le_r (fun o h => h (by simp [structured_data.V])) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have det_bound_divisibility : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • (0 : 𝓞 L))).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two_of]
  have hgx : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • (0 : 𝓞 L))).map p.1.ι =
      matrix_from_fin3 ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3]
  have hc := (w.res p).field_volume_difference_bound D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal det_bound_divisibility hgx hyI
    (dist_preserved_under_res hX.1 t y h_directed)
  rw [Real.coe_toNNReal _ h_poly_coeff_nonneg.le] at hc
  rw [identity_field_sieve_distance_height_bounds]
  have hG : D.theta_automorphic_forms.scaled_power_matrix * 0 + D.theta_automorphic_forms.D₁ ≤ D.theta_automorphic_forms.step_infimum_submodule t ∅ := by
    rw [counting_function_formula D.theta_automorphic_forms D.shift_join ht, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg t.2 (Finset.sum_nonneg fun _ _ => eval_nonneg _ _))
  have h := diophantine_approximation_bound_field_sieve_quadratic_bounds hβ (by linarith) D.T_pow_60_le_k_field_sieve_distance_height_bounds D.theta_automorphic_forms.beta_le_complexity D.cur.bound_N_times_T_inv hyg D.cur.error_bound_ratio D.error_bound_triple_times hG hc
  unfold matrix_step_function_data_structure.o
  linarith

end matrix_step_function_data_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds
