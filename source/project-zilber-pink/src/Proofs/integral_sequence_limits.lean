module
public import Proofs.schmidt_decomposition_approximation
public import Proofs.arithmetic_configuration_bilinear
import Proofs.ultrafilter_lambda_convergence

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R}

def onepoint_image_finset_probabilistic_independence_bounds (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem function_injective (k : ℕ) : Function.Injective (onepoint_image_finset_probabilistic_independence_bounds k) := fun v w h => by
  simp only [onepoint_image_finset_probabilistic_independence_bounds, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def den : transcendental_witness → integer_sequences
  | .fin _ => 1
  | .inf u => ring_hom_agreement_on_vanishing_elements u
theorem fourier_expansion_as_linear_combination (𝔭 : transcendental_witness) (X Y : indexed_integer_family_abbrev) : 𝔭.four_point_cayley_matrix X Y = den 𝔭 • X + 𝔭.summand_weight • Y := by
  cases 𝔭 <;> simp [transcendental_witness.four_point_cayley_matrix, transcendental_witness.summand_weight, den]
theorem num_den_in_ring_of_int_seq {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) : R.subexponential_growth_ultrafilter_limit_independence 𝔭.summand_weight ∧ R.subexponential_growth_ultrafilter_limit_independence (den 𝔭) := by
  cases 𝔭 with
  | fin u => exact ⟨h.2.1, ultrafilter_growth_data.constant_is_subexponential 1⟩
  | inf u => exact ⟨ultrafilter_growth_data.constant_is_subexponential 1, h.2.1⟩
theorem num_den_coprime_nondivisible_eventually {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.summand_weight i) (den 𝔭 i) ∧ ∀ v, 𝔭.summand_weight i ≠ onepoint_image_finset_probabilistic_independence_bounds k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v boolean_component_weight => ?_⟩
    simp only [transcendental_witness.summand_weight, den, onepoint_image_finset_probabilistic_independence_bounds, ring_hom_agreement_on_vanishing_elements, transcendental_witness.u, Pi.one_apply, mul_one] at boolean_component_weight hi
    omega
  | inf u =>
    refine ⟨?_, isCoprime_one_left, fun v boolean_component_weight => ?_⟩
    · simp only [den, ring_hom_agreement_on_vanishing_elements, transcendental_witness.u] at hi ⊢
      omega
    · simp only [transcendental_witness.summand_weight, den, onepoint_image_finset_probabilistic_independence_bounds, ring_hom_agreement_on_vanishing_elements, transcendental_witness.u, Pi.one_apply] at boolean_component_weight hi
      nlinarith

theorem tendsto_log_u_div_J {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.log_limit_convergence

theorem limit_inequality_from_eventual_bound {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.structure_lt_m y x.1) (hz : S.structure_lt_m z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * normed_smul_metric_space.p_adic_norm_formula (y i).is_rat_of ^ 2 -
      k * (L i * normed_smul_metric_space.p_adic_norm_formula (z i).is_rat_of * normed_smul_metric_space.p_adic_norm_formula (y i).is_rat_of) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * p_adic_norm_formula x ^ 2 - k * (l * p_adic_norm_formula c * p_adic_norm_formula x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (mirror_pair_structure.structure_lt_m.tendsto_norm_smul_seq hy).2.1
  have nz := (mirror_pair_structure.structure_lt_m.tendsto_norm_smul_seq hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add (mirror_pair_structure.good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg hy.1).1).sub
    ((mirror_pair_structure.good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, lam_pos_parameter_bounds_inequalities S, ultrafilter_growth_data.tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi hl hj
  have hs : 0 < (S.lam i : ℝ) ^ 2 * R.J i := by positivity
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hi hs.le)
  field_simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.schmidt_decomposition_data Z α γ w (k + 1) (onepoint_image_finset_probabilistic_independence_bounds k) a)

abbrev height_range_card (S : mirror_pair_structure R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

private theorem approx_map_preserves_norm {A : matroid_structure_entropy_decomposition_determinant_3} (g : exists_renaming_subgroup) (y : A.M.F) :
    normed_smul_metric_space.p_adic_norm_formula (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y).is_rat_of = normed_smul_metric_space.p_adic_norm_formula y.is_rat_of := by
  have e : ∀ z, normed_smul_metric_space.p_adic_norm_formula (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g z) = normed_smul_metric_space.p_adic_norm_formula z := fun z => by
    rw [normed_smul_metric_space.p_adic_norm_formula, normed_smul_metric_space.p_adic_norm_formula]
    conv_lhs => rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero g]
    exact (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq _ _
  simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of]
  rw [admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2, ← admissible_structure_entropy_decomposition_determinant.commutes_with_group_action, e]

theorem edge_satisfies_degree_condition (i : ℕ) : arithmetic_configuration S.d (F.E i) (height_range_card S a i) (S.d.D (F.epsilon_M i)) (normed_smul_metric_space.p_adic_norm_formula (F.epsilon_M i).is_rat_of) where
  parameterized_level_map v := by simp [F.parameterized_level_map, onepoint_image_finset_probabilistic_independence_bounds]
  range := F.range i
  height v := by
    rw [F.z]
    exact S.d.degree_invariant_under_torsor _ (F.rep.1.fin i)
  norm v := by
    rw [F.z]
    exact approx_map_preserves_norm _ _

theorem edge_z_zero_equals_vertex (i : ℕ) : (F.E i).z 0 = F.epsilon_M i := by
  rw [F.z, F.weight_at_most_one 0 (by simp [onepoint_image_finset_probabilistic_independence_bounds])]
  exact one_smul _ _

theorem c0_tendsto_zero : Tendsto (fun i => error_term_polynomial S.c₀ (k + 1) (height_range_card S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3]
  exact weighted_expression_over_lambda_sq_J_tends_to_zero _ _ _ (val_le_p_mul_val S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem fin_depth_height_inequality_arithmetic_config_height_3 {u : ℕ → ℕ} (hu : (transcendental_witness.fin u).base_change_data R) (hy : S.structure_lt_m y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).box_sum_over_finite_set (imag_det_def (u i, 1))) :
    (transcendental_witness.fin u).depth R * p_adic_norm_formula x ^ 2 - k * ((transcendental_witness.fin u).depth R * p_adic_norm_formula (S.is_rat_trunc a (S.K Z w)) * p_adic_norm_formula x) + S.ht y -
      (k + 1) * S.ht F.epsilon_M ≤ (transcendental_witness.fin u).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν (S.is_rat_trunc a (S.K Z w))) := by
  have key := limit_inequality_from_eventual_bound hy F.rep (tendsto_log_u_div_J hu).1 (S.normalized_sum_converges_to (v := u) hu.2.1 hy F.rep) (c0_tendsto_zero F) k (by
    filter_upwards [e, hu.1] with i block_index_injection hi
    simpa only [block_index_injection, edge_z_zero_equals_vertex, transcendental_witness.u] using (edge_satisfies_degree_condition F i).fin S.hA.elliptic_height_decomp hi)
  have one : (transcendental_witness.fin fun _ => 1).depth R = 0 := ultrafilter_growth_data.ultralimit_unique (by simp [transcendental_witness.u])
  rwa [S.power_factorization_of u (fun _ => 1) u 1 x _ (fun i => by simp) hu one (by exact ultrafilter_growth_data.constant_is_subexponential 1)
    (.of_forall fun _ => one_ne_zero), Nat.cast_one, one_smul] at key

theorem inf_depth_height_inequality_arithmetic_config_height_3 {u : ℕ → ℕ} (hu : (transcendental_witness.inf u).base_change_data R) (hy : S.structure_lt_m y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).box_sum_over_finite_set (imag_det_def (1, u i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (F.E i).is_real_vector) :
    (transcendental_witness.inf u).depth R * p_adic_norm_formula x ^ 2 - k * ((transcendental_witness.inf u).depth R * p_adic_norm_formula (S.is_rat_trunc a (S.K Z w)) * p_adic_norm_formula x) + S.ht y -
      (k + 1) * S.ht F.epsilon_M ≤ (transcendental_witness.inf u).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).ν (S.is_rat_trunc a (S.K Z w))) := by
  have hac : ∀ i, 0 < (fun _ => 1 : ℕ → ℕ) i ∧ (fun _ => 1 : ℕ → ℕ) i ≤ max (u i) 1 :=
    fun i => ⟨one_pos, le_max_right _ _⟩
  have hc : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements fun i => max (u i) 1) := by
    refine hu.2.1.elim fun C hC => ⟨C, ?_⟩
    filter_upwards [hC, hu.1] with i hi h2
    simpa [ring_hom_agreement_on_vanishing_elements, transcendental_witness.u, max_eq_left (show 1 ≤ u i by simp only [transcendental_witness.u] at h2; omega)] using hi
  have joint_condition_transfer : ∀ᶠ i in (R.U : Filter ℕ), max (u i) 1 = u i :=
    hu.1.mono fun i hi => max_eq_left (by simp only [transcendental_witness.u] at hi; omega)
  have size := val_le_p_mul_val S (2 * a)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ((k + 1) * height_range_card S a i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (F.epsilon_M i) (height_range_card S a i) ∧
      (((k + 1) * height_range_card S a i : ℕ) : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i ∧
      (height_range_card S a i : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i := by
    filter_upwards [e, size] with i block_index_injection hi
    have hR : (F.E i).is_real_vector = (k + 1) * height_range_card S a i := by
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hz := (F.E i).int 0
    rw [edge_z_zero_equals_vertex, F.range] at hz
    refine ⟨hR ▸ block_index_injection.2, hz, ?_, ?_⟩
    · push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg k))) (Nat.cast_nonneg _))
  have key := limit_inequality_from_eventual_bound hy F.rep (tendsto_log_u_div_J hu).1 (S.tendsto_normalized_distance hac hc hy F.rep hρ) (c0_tendsto_zero F) k (by
    filter_upwards [e, hu.1, joint_condition_transfer] with i block_index_injection hi hs
    simpa only [block_index_injection.1, hs, Nat.cast_one, div_one, edge_z_zero_equals_vertex, transcendental_witness.u] using (edge_satisfies_degree_condition F i).good_map_inter S.hA.elliptic_height_decomp hi)
  have hξ : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log ((max (u i) 1 : ℕ) / ((fun _ => 1 : ℕ → ℕ) i : ℕ))) =
      1 * (transcendental_witness.inf u).depth R := by
    rw [one_mul]
    refine ultrafilter_growth_data.ultralimit_unique ((tendsto_log_u_div_J hu).1.congr' (joint_condition_transfer.mono fun i hi => ?_))
    simp [hi, transcendental_witness.u]
  rwa [S.depth_scaling_identity hac hc u 1 x _ hu hξ, one_smul] at key

theorem general_depth_height_inequality_arithmetic_config_height_3 {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (hy : S.structure_lt_m y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).box_sum_over_finite_set (imag_det_def (𝔭.summand_weight i, den 𝔭 i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (F.E i).is_real_vector) :
    𝔭.depth R * p_adic_norm_formula x ^ 2 - k * (𝔭.depth R * p_adic_norm_formula (S.K Z w) * p_adic_norm_formula x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).ν (S.is_rat_trunc a (S.K Z w))) := by
  have base : 𝔭.depth R * p_adic_norm_formula x ^ 2 - k * (𝔭.depth R * p_adic_norm_formula (S.is_rat_trunc a (S.K Z w)) * p_adic_norm_formula x) + S.ht y -
      (k + 1) * S.ht F.epsilon_M ≤ 𝔭.depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).ν (S.is_rat_trunc a (S.K Z w))) := by
    cases 𝔭 with
    | fin u => exact fin_depth_height_inequality_arithmetic_config_height_3 F h hy (e.mono fun i hi => by simpa [transcendental_witness.summand_weight, den] using hi.1)
    | inf u => exact inf_depth_height_inequality_arithmetic_config_height_3 F h hy (e.mono fun i hi => by simpa [transcendental_witness.summand_weight, den] using hi)
  have d0 := (tendsto_log_u_div_J h).2
  have n0 : 0 ≤ p_adic_norm_formula x := dist_nonneg
  have hc : k * (𝔭.depth R * p_adic_norm_formula (S.is_rat_trunc a (S.K Z w)) * p_adic_norm_formula x) ≤ k * (𝔭.depth R * p_adic_norm_formula (S.K Z w) * p_adic_norm_formula x) := by
    gcongr
    exact S.truncation_op_monotone a _
  have hz : (k + 1) * S.ht F.epsilon_M ≤ (k + 1) * S.D (S.K Z w) := by
    gcongr
    exact F.ht
  linarith [S.height_bound_by_D hy]

end entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
