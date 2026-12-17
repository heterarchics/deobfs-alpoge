module
public import Proofs.field_sieve_height_constructions
public import Proofs.field_volume_ratio_bound
public import Proofs.reduction_map_commutes
public import Proofs.trunc_adjugate_symplectic
public import Proofs.unipotent_lattice_error
public import Proofs.residual_pairing_preservation
public import Proofs.vojta_integral_functional
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem outer_measure_empty_le_r {A : saturation_set → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : probability_x A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [probability_x, hA, hr]

theorem card_fintype_exp_bound {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (uniform_ball D' q) : ℝ) ≤ Real.exp (2 * T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

theorem cardinality_bounds_for_finite_types {K A e β T G D1 dg fiber_norm_scaling ci X M : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) (hK : T ^ 60 ≤ K) (hA : β ≤ A)
    (he : e ≤ β ^ 2 * T ^ 30) (cl_plus_aj_bound : K * G - 2 * e ≤ ci) (eigenvalue_equation_for_P_e : dg ≤ K * D1 + e) (hnr : 3 * fiber_norm_scaling ≤ e)
    (hG : A * M + D1 ≤ G) (hc : (ci - dg - 6 * fiber_norm_scaling) / (K * A) ≤ X) : M - 20 * β * T ^ (-20 : ℤ) ≤ X := by
  have h_poly_coeff_nonneg : 0 < A := lt_of_lt_of_le hβ hA
  have h_t_squared : 0 < T ^ 60 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le h_t_squared hK
  have hKA : 0 < K * A := mul_pos hK0 h_poly_coeff_nonneg
  have hnum : K * A * M - 5 * e ≤ ci - dg - 6 * fiber_norm_scaling := by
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
  have h5 : (K * A * M - 5 * e) / (K * A) ≤ (ci - dg - 6 * fiber_norm_scaling) / (K * A) :=
    div_le_div_of_nonneg_right hnum hKA.le
  linarith

section valuation_pullback_relations

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

theorem eval_scaled_by_constant (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) (hA : 0 ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) (i) :
    single_weight_integral_sum sc.n (signed_divisors.b i) = signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * single_weight_integral_sum sc.n (signed_divisors.a i) := by
  simp only [single_weight_integral_sum, structured_data.b, NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

theorem eval_nonneg (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ single_weight_integral_sum n a :=
  Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)

theorem counting_function_formula (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) {lo hi t : ℝ} (h_ball_bound_2 : signed_divisors.parameter_conditions lo hi)
    (ht : hi ≤ t) :
    signed_divisors.atom_collection t ∅ = t * ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) + signed_divisors.D₁ := by
  unfold structured_data.atom_collection structured_data.D₁ integrated_difference_real
  rw [Finset.sum_empty, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ => setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  have hb : ((signed_divisors.b (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ) m μ) =
      (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ) * ((signed_divisors.a (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.a (some (.inr signed_divisors.j), signed_divisors.τ) m μ) := by
    simp only [structured_data.b, NNReal.coe_mul]; ring
  by_cases hd : (signed_divisors.a (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.a (some (.inr signed_divisors.j), signed_divisors.τ) m μ = 0
  · simp only [hb, hd, mul_zero, zero_mul, zero_div]
  · have exists_orthogonal_nilpotent_element : min t μ = μ := min_eq_right ((h_ball_bound_2 m μ hd).2.trans ht)
    simp only [exists_orthogonal_nilpotent_element]
    exact mul_div_cancel_right₀ _ hμ0.ne'

end valuation_pullback_relations

namespace matrix_step_function_data_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (D : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem dist_preserved_under_res {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • gamma_condition w.W Z) ≤ 3) :
    dist (t • gamma_condition (w.A.res p.1.P) Z) ((w.res p).field_map y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  rw [← additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.projection_commutes_with_local_section w.tomasking_structure p one_point_weighted_sum_probabilistic_independence_bounds]
  change dist (t • (w.res p).field_map (gamma_condition w.W Z)) _ ≤ 3
  rw [← (w.res p).proj_smul_x t, dist_comm]
  exact (additive_combinatorics_sieve.Field.masking_structure.map_is_lipschitz_one_lattice_configuration_box_element w.tomasking_structure p y _).trans hy

theorem identity_field_sieve_distance_height_bounds : D.def_height_bounds_and_constructions_2 = (w.res p).enumerate_inl_index D.cur.D.prime_power_vanishing D.cur.k D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal := rfl

theorem error_bound_triple_times : 3 * p_adic_norm_formula ((w.res p).field_specialization_construction D.cur.D.prime_power_vanishing) ≤ D.cur.err := by
  rw [(w.res p).specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.prime_power_vanishing (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.orbit_stabilizer_counting

theorem T_pow_60_le_k_field_sieve_distance_height_bounds : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem sum_scoring_identity :
    ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.b (some (.inr D.signed_divisors.j), τ')) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * D.def_height_bounds_and_constructions_5 := by
  have hA : 0 ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := g.beta_pos_x.le.trans D.signed_divisors.beta_le_complexity
  simp only [eval_scaled_by_constant D.signed_divisors hA, matrix_step_function_data_structure.def_height_bounds_and_constructions_5, Finset.mul_sum]

theorem lower_bound_scaled_distance (t : ℝ≥0) (main_hypothesis_bundle_instance : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.def_height_bounds_and_constructions_5 - D.o ≤ martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (t • D.is_eisenstein_conjugate D.Y) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.digit_weighted_with_piecewise_gamma := by
  have hβ : 0 < g.β := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_poly_coeff_nonneg : 0 < D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := lt_of_lt_of_le hβ D.signed_divisors.beta_le_complexity
  have val_eq_one_3 : (1 : ℝ) ≤ t := by exact_mod_cast main_hypothesis_bundle_instance
  have hY : proper_analytic_action_data D.Y := D.signed_divisors.proper_action_2 (.inr ())
  obtain ⟨y, hyI, h_directed, hyg⟩ := D.cur.h_approximation_bound_3 (t : ℝ) val_eq_one_3 ht' (uniform_ball w.D (algebraic_closure_Q_in_C (.inr ())))
    (card_fintype_exp_bound valuation_subring_integral.le (D.signed_divisors.h_galois_bound_2 (.inr ())).2) D.Y hY (fun x => inv_apply_2 (w.ext_galois_basis 1) x)
    (outer_measure_empty_le_r (fun o h => h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have differentiability_of_matrix_determinant : (tomain_hypotheses_bundle_automorphic_transfer_framework_2 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [tomain_hypotheses_bundle_automorphic_transfer_framework_2, Matrix.det_fin_two]
  have hF : toF (tomain_hypotheses_bundle_automorphic_transfer_framework_2 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint L) := by
    rw [infinity_maps_to_symplectic_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp [tomain_hypotheses_bundle_automorphic_transfer_framework_2, toF]
  have hgx : (tomain_hypotheses_bundle_automorphic_transfer_framework_2 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    rw [infinity_maps_to_symplectic_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp [tomain_hypotheses_bundle_automorphic_transfer_framework_2]
  have hc := (w.res p).field_volume_difference_bound D.cur.D.prime_power_vanishing D.cur.k D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal differentiability_of_matrix_determinant hgx hyI
    (dist_preserved_under_res hY.1 t y h_directed)
  rw [hF, Real.coe_toNNReal _ h_poly_coeff_nonneg.le] at hc
  rw [identity_field_sieve_distance_height_bounds]
  have hG : D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * (t * D.def_height_bounds_and_constructions_5) + D.signed_divisors.D₁ ≤ D.signed_divisors.atom_collection t ∅ := by
    rw [counting_function_formula D.signed_divisors D.holds_for_small_eta ht, D.sum_scoring_identity]; exact le_of_eq (by ring)
  unfold matrix_step_function_data_structure.o
  exact cardinality_bounds_for_finite_types hβ (by linarith) D.T_pow_60_le_k_field_sieve_distance_height_bounds D.signed_divisors.beta_le_complexity D.cur.bound_N_times_T_inv hyg D.cur.minpoly_degree_le_dim D.error_bound_triple_times hG hc

theorem height_upper_bound_zero (t : ℝ≥0) (main_hypothesis_bundle_instance : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.is_eisenstein_conjugate D.signed_divisors.X) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.digit_weighted_with_piecewise_gamma := by
  have hβ : 0 < g.β := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_poly_coeff_nonneg : 0 < D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := lt_of_lt_of_le hβ D.signed_divisors.beta_le_complexity
  have val_eq_one_3 : (1 : ℝ) ≤ t := by exact_mod_cast main_hypothesis_bundle_instance
  have hX : proper_analytic_action_data D.signed_divisors.X := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.joint_valid_implies_component_valid (E := D.signed_divisors.X) (E' := fun o => (D.signed_divisors.T₀ o, D.signed_divisors.T₁ o)) D.signed_divisors.equiv_extension_preserves_injectivity
  have hu : ∀ v, D.signed_divisors.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.h_cn_range v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_directed, hyg⟩ := D.cur.house_log_bound_3 0 hu hh (t : ℝ) val_eq_one_3 ht' (uniform_ball w.D N)
    (card_fintype_exp_bound valuation_subring_integral.le D.signed_divisors.h_galois_bound_3.2) D.signed_divisors.X hX (fun x => inv_apply_2 (w.ext_galois_basis 1) x)
    (outer_measure_empty_le_r (fun o h => h (by simp [structured_data.V])) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have differentiability_of_matrix_determinant : (modified_weights (D.signed_divisors.τ • (0 : 𝓞 L))).det = 1 := by simp [modified_weights, Matrix.det_fin_two_of]
  have hgx : (modified_weights (D.signed_divisors.τ • (0 : 𝓞 L))).map p.1.ι =
      one_point_matrix_matrix_step_filtration_foundations ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [modified_weights, one_point_matrix_matrix_step_filtration_foundations]
  have hc := (w.res p).field_volume_difference_bound D.cur.D.prime_power_vanishing D.cur.k D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal differentiability_of_matrix_determinant hgx hyI
    (dist_preserved_under_res hX.1 t y h_directed)
  rw [Real.coe_toNNReal _ h_poly_coeff_nonneg.le] at hc
  rw [identity_field_sieve_distance_height_bounds]
  have hG : D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * 0 + D.signed_divisors.D₁ ≤ D.signed_divisors.atom_collection t ∅ := by
    rw [counting_function_formula D.signed_divisors D.holds_for_small_eta ht, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg t.2 (Finset.sum_nonneg fun _ _ => eval_nonneg _ _))
  have h := cardinality_bounds_for_finite_types hβ (by linarith) D.T_pow_60_le_k_field_sieve_distance_height_bounds D.signed_divisors.beta_le_complexity D.cur.bound_N_times_T_inv hyg D.cur.minpoly_degree_le_dim D.error_bound_triple_times hG hc
  unfold matrix_step_function_data_structure.o
  linarith

end matrix_step_function_data_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds
